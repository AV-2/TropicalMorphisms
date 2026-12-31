# Shards: the full-dimensional morphisms of one combinatorial type H at one degree d (genus
# g = 2d - 2), stored in their own SQLite file, plus a catalogue of shards.
#
# A shard is filled by wall crossing: every node's walls are explored and the regrown morphisms whose
# H is isomorphic to the shard's H are kept. The morphisms of one type can fall into several pieces
# that are connected only through other types, so the search may also take up to `maxdetour`
# consecutive steps through other types ("transit" nodes, stored with inH = 0). Several worker
# processes may work on one shard: they claim batches of frontier nodes (state 0 → 1) and mark
# them done (state 2) in the same transaction that inserts the new nodes. A shard is CLOSED when
# no node is in the frontier or claimed. Closed is not yet certified complete: morphisms of type H
# that are only connected to the shard through other types would be missed; certification is by
# the fibre sum (= Catalan number C_{g/2}).

const SHARD_SCHEMA = [
    "PRAGMA journal_mode=WAL",
    "PRAGMA synchronous=NORMAL",
    """CREATE TABLE IF NOT EXISTS meta(key TEXT PRIMARY KEY, value TEXT)""",
    """CREATE TABLE IF NOT EXISTS node(
        id INTEGER PRIMARY KEY,
        digest BLOB NOT NULL UNIQUE,   -- canonical form of X(φ), 16 bytes
        datum BLOB NOT NULL,           -- encode(M)
        mult INTEGER NOT NULL,         -- |Mult|
        D INTEGER, lT INTEGER, tripods INTEGER, cycdil INTEGER, depth INTEGER,
        state INTEGER NOT NULL DEFAULT 0,   -- 0 frontier, 1 claimed, 2 done
        worker INTEGER,
        inH INTEGER NOT NULL DEFAULT 1,     -- 1: of the shard's type; 0: transit node of another type
        detour INTEGER NOT NULL DEFAULT 0)  -- number of steps since the last node of the shard's type""",
    """CREATE INDEX IF NOT EXISTS node_open ON node(state) WHERE state < 2""",
    """CREATE TABLE IF NOT EXISTS anomaly(id INTEGER PRIMARY KEY, node INTEGER, text TEXT)""",
    """CREATE TABLE IF NOT EXISTS progress(t REAL, worker INTEGER, processed INTEGER, nodes INTEGER,
        walls INTEGER, unbalanced INTEGER)""",
]

const CATALOG_SCHEMA = [
    "PRAGMA journal_mode=WAL",
    """CREATE TABLE IF NOT EXISTS shard(
        id INTEGER PRIMARY KEY, d INTEGER, g INTEGER, hdigest BLOB, hedges TEXT, file TEXT,
        status TEXT, created REAL, closed_at REAL, nodes INTEGER, UNIQUE(d, hdigest))""",
]

digest_bytes(x::UInt128) = collect(reinterpret(UInt8, [x]))
bytes_digest(b::AbstractVector{UInt8}) = reinterpret(UInt128, collect(b))[1]

# store big integers exactly: as INTEGER when they fit, as TEXT otherwise
_dbint(x::Integer) = typemin(Int64) <= x <= typemax(Int64) ? Int64(x) : string(x)

function open_db(path::AbstractString, schema)
    db = SQLite.DB(path)
    # 5 minutes: with 60 s, finishers crashed on 'database is locked' while many types were certified and backed up
    SQLite.busy_timeout(db, 300_000)
    for s in schema
        foreach(identity, DBInterface.execute(db, s))   # step to completion (PRAGMAs return a row)
    end
    foreach(identity, DBInterface.execute(db, "PRAGMA cache_size=-131072"))   # 128 MB page cache
    any(s -> occursin("CREATE TABLE IF NOT EXISTS node(", s), schema) && check_digest_version!(db, path)
    return db
end

"""
    check_digest_version!(db, path)

A shard's digests must be of this process's version ([`DIGEST_VERSION`](@ref)), and so must its data
directory's (the file DIGEST_VERSION in `<dir>`, the shard being `<dir>/d<d>/<hex>.sqlite`). A shard's
version is its meta `digest_version` (absent = 1); a new, empty shard is stamped with this process's
version. Raises an error on any mismatch: a shard of the other version must be migrated first
(`tm-migrate-digest`, rust/tm).
"""
function check_digest_version!(db, path::AbstractString)
    v = DIGEST_VERSION[]
    dv = dir_digest_version(dirname(dirname(abspath(path))))
    dv == v || error("$path: its data directory has digest version $dv, this process $v ",
        "(TM_DIGEST_VERSION, or shards/DIGEST_VERSION in the working directory)")
    s = meta_value(db, "digest_version")
    if s === nothing
        if isempty(collect(DBInterface.execute(db, "SELECT 1 FROM node LIMIT 1")))
            set_meta!(db, "digest_version", v)
            return
        end
        s = "1"
    end
    parse(Int, s) == v || error("$path has digest version $s, this process $v: migrate it first (tm-migrate-digest)")
    return
end

"""
    check_source_digest_version(db, path)

The same check for a shard opened read-only as a transfer source. Minimal sources without a meta table
(built from archives, with zero digests that transfer does not compare) pass.
"""
function check_source_digest_version(db, path::AbstractString)
    isempty(collect(DBInterface.execute(db, "SELECT 1 FROM sqlite_master WHERE type='table' AND name='meta'"))) && return
    s = meta_value(db, "digest_version")
    v = s === nothing ? 1 : parse(Int, s)
    v == DIGEST_VERSION[] || error("source $path has digest version $v, this process $(DIGEST_VERSION[])")
    return
end

open_catalog(dir::AbstractString) = open_db(joinpath(dir, "catalog.sqlite"), CATALOG_SCHEMA)

function with_transaction(f, db)
    DBInterface.execute(db, "BEGIN IMMEDIATE")
    try
        r = f()
        DBInterface.execute(db, "COMMIT")
        return r
    catch
        DBInterface.execute(db, "ROLLBACK")
        rethrow()
    end
end

"""Lossy table of 64-bit wall fingerprints: false negatives only cause redundant work."""
struct WallCache
    tab::Vector{UInt64}
end
WallCache(bits::Int=22) = WallCache(zeros(UInt64, 1 << bits))

"""
    shared_wall_cache(shard_id; bits=25) -> WallCache

A wall cache in shared memory (/dev/shm), used by all workers of one shard and kept across worker
restarts (2^bits slots of 8 bytes; 25 bits = 256 MB). Concurrent writes may lose entries, which
only causes redundant work.
"""
function shared_wall_cache(shard_id::Int; bits::Int=25)
    # keyed by the digest version (v1 keeps its old name; the cleanup patterns tm_walls_shard* match both)
    path = "/dev/shm/tm_walls_shard$(shard_id)_$(bits)" * (DIGEST_VERSION[] == 1 ? "" : "_v$(DIGEST_VERSION[])")
    n = 1 << bits
    io = open(path, isfile(path) ? "r+" : "w+")
    filesize(path) < 8n && truncate(io, 8n)
    tab = Mmap.mmap(io, Vector{UInt64}, n; shared=true)
    close(io)
    return WallCache(tab)
end

"""Return true if `h` was present; otherwise insert it (possibly evicting) and return false."""
function seen_before!(c::WallCache, h::UInt128)
    key = (h % UInt64) | UInt64(1)
    mask = UInt64(length(c.tab) - 1)
    i = key & mask
    for _ in 1:16
        v = c.tab[i+1]
        v == key && return true
        if v == 0
            c.tab[i+1] = key
            return false
        end
        i = (i + 1) & mask
    end
    c.tab[(key&mask)+1] = key
    return false
end

"""Node data computed from a gluing datum."""
function node_row(M::GluingDatum, g::Int, digest::UInt128, depth::Int; inH::Int=1, detour::Int=0)
    info = fd_analyze(M, g)
    info === nothing && error("not full-dimensional: $M")
    dil, cyc = cycle_dilation(M, info)
    return (digest_bytes(digest), encode(M), _dbint(abs(info.mult)), _dbint(row_scaling(info)), info.lT,
        tripod_blocks(M, info), any(dil .& cyc) ? 1 : 0, depth, inH, detour), info
end

"""
    random_type_walk(E, rng; steps) -> (M, digest)

A random walk across walls from a random caterpillar seed: at each step a random edge is
contracted and a random adjacent chamber other than the current one is entered.
"""
function random_type_walk(E::EngineA, rng::AbstractRNG; steps::Int=5 * (3E.g - 3))
    bs = ballot_sequences(E.g)
    M = caterpillar_seed(E.g, bs[rand(rng, 1:length(bs))])
    dg = morphism_digest(M, analyze_graph(M))
    for _ in 1:steps
        t1 = rand(rng, 1:M.ne)
        res = deform_edge(E, M, t1, dg)
        res.status == :ok || continue
        others = [c for c in res.uniq if c.digest != dg]
        isempty(others) && continue
        ch = others[rand(rng, 1:length(others))]
        M = dtm_to_gluing(ch.Tp, ch.Gp, E.d)
        dg = ch.digest
    end
    return M, dg
end

"""
    create_shard(dir, d, M, digest) -> (shard_id, path) or nothing if the type is already catalogued

Registers the type of `M` in the catalogue and creates its shard file with `M` as the seed.
"""
function create_shard(dir::AbstractString, d::Int, M::GluingDatum, digest::UInt128)
    g = 2d - 2
    G = analyze_graph(M)
    hd = H_digest(G)
    nH, hedges = H_edge_list(G)
    cat = open_catalog(dir)
    hex = string(hd, base=16, pad=32)
    rel = joinpath("d$d", "$hex.sqlite")
    id = with_transaction(cat) do
        r = [x[1] for x in DBInterface.execute(cat, "SELECT id FROM shard WHERE d=? AND hdigest=?", (d, digest_bytes(hd)))]
        isempty(r) || return nothing
        DBInterface.execute(cat, "INSERT INTO shard(d, g, hdigest, hedges, file, status, created, nodes) VALUES (?,?,?,?,?,?,?,?)",
            (d, g, digest_bytes(hd), string(hedges), rel, "open", time(), 1))
        return SQLite.last_insert_rowid(cat)
    end
    close(cat)
    id === nothing && return nothing
    mkpath(joinpath(dir, "d$d"))
    path = joinpath(dir, rel)
    db = open_db(path, SHARD_SCHEMA)
    row, _ = node_row(M, g, digest, 0)
    DBInterface.execute(db, "INSERT OR IGNORE INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour) VALUES (?,?,?,?,?,?,?,?,?,?)", row)
    for (k, v) in (("d", d), ("g", g), ("hdigest", hex), ("hedges", string(hedges)), ("nH", nH))
        DBInterface.execute(db, "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", (k, string(v)))
    end
    close(db)
    return id, path
end

pid_alive(pid::Integer) = ccall(:kill, Cint, (Cint, Cint), pid, 0) == 0

"""Return claims of dead workers to the frontier."""
function release_dead_claims!(db)
    pids = [Int(r[1]) for r in DBInterface.execute(db, "SELECT DISTINCT worker FROM node WHERE state=1 AND state < 2")]
    for p in pids
        pid_alive(p) && p != getpid() && continue
        p == getpid() && continue
        DBInterface.execute(db, "UPDATE node SET state=0, worker=NULL WHERE state=1 AND state < 2 AND worker=?", (p,))
    end
end

"""
    work_on_shard(dir, shard_id; batch, log, stop) -> :closed or :stopped

Fill a shard by type-restricted wall crossing until no frontier is left (or `stop()` is true).
"""
# Control files written by the supervisor: control/stop_all, control/stop_<pid>, control/pause_<pid>.
control_file(dir, name) = joinpath(dir, "control", name)
should_stop(dir) = isfile(control_file(dir, "stop_all")) || isfile(control_file(dir, "stop_$(getpid())"))
function wait_while_paused(dir)
    while isfile(control_file(dir, "pause_$(getpid())")) && !should_stop(dir)
        sleep(2.0)
    end
end

function work_on_shard(dir::AbstractString, shard_id::Int; batch::Int=16, io::IO=stdout, maxdetour::Int=0,
    stop::Function=() -> should_stop(dir), progress_every::Float64=60.0, shared_cache::Bool=true)
    cat = open_catalog(dir)
    rows = [(Int(r[1]), String(r[2]), bytes_digest(r[3])) for r in
            DBInterface.execute(cat, "SELECT d, file, hdigest FROM shard WHERE id=?", (shard_id,))]
    close(cat)
    d, rel, hd = rows[1]
    g = 2d - 2
    path = joinpath(dir, rel)
    db = open_db(path, SHARD_SCHEMA)
    E = EngineA(g)
    # shared (/dev/shm, 256 MB) for long-lived shards worked on by several workers; private (32 MB)
    # for short visits, so that /dev/shm does not fill up with caches of abandoned shards
    cache = shared_cache ? shared_wall_cache(shard_id) : WallCache(22)
    me = getpid()
    seen = Dict{UInt128,Int}()     # digest => smallest detour sent to the database by this worker
    processed = 0
    nwalls = 0
    unbalanced = 0
    found = 0
    t0 = time()
    tlast = t0
    # "AND state < 2" lets SQLite use the partial index node_open (it cannot infer it from state=0);
    # without it the claim scans the table through every explored node (0.4 s per batch at 6 M nodes)
    claim = SQLite.Stmt(db, """UPDATE node SET state=1, worker=? WHERE id IN
        (SELECT id FROM node WHERE state=0 AND state < 2 ORDER BY id LIMIT ?) RETURNING id, digest, datum, depth, detour""")
    # a node reached again with a shorter detour is re-opened, so that it can reach further
    ins = SQLite.Stmt(db, """INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour)
        VALUES (?,?,?,?,?,?,?,?,?,?) ON CONFLICT(digest) DO UPDATE SET
        state = CASE WHEN node.state = 2 THEN 0 ELSE node.state END, detour = excluded.detour
        WHERE excluded.detour < node.detour RETURNING inH""")
    done = SQLite.Stmt(db, "UPDATE node SET state=2 WHERE id=?")
    anom = SQLite.Stmt(db, "INSERT INTO anomaly(node, text) VALUES (?, ?)")
    with_transaction(() -> release_dead_claims!(db), db)
    println(io, "worker $me on shard $shard_id (d=$d, g=$g) file $rel")
    flush(io)
    while true
        maybe_gc!()
        wait_while_paused(dir)
        if stop()
            # hand back nothing: claims are only held inside a batch
            close(db)
            return :stopped
        end
        claimed = with_transaction(db) do
            [(Int(r[1]), bytes_digest(r[2]), decode(r[3]), Int(r[4]), Int(r[5])) for r in DBInterface.execute(claim, (me, batch))]
        end
        if isempty(claimed)
            nclaimed = [Int(r[1]) for r in DBInterface.execute(db, "SELECT count(*) FROM node WHERE state=1 AND state < 2")][1]
            if nclaimed == 0
                n = [Int(r[1]) for r in DBInterface.execute(db, "SELECT count(*) FROM node WHERE inH=1")][1]
                cat = open_catalog(dir)
                DBInterface.execute(cat, "UPDATE shard SET closed_at=?, nodes=? WHERE id=?", (time(), n, shard_id))
                close(cat)
                println(io, "shard $shard_id closed with $n nodes")
                flush(io)
                close(db)
                return :closed
            end
            with_transaction(() -> release_dead_claims!(db), db)
            sleep(2.0)
            continue
        end
        newrows = Any[]
        anomalies = Tuple{Int,String}[]
        for (id, dg, M, depth, detour) in claimed
            for t1 in 1:M.ne
                # walls are de-duplicated only for nodes of the shard's type: a transit node may
                # need to re-explore a wall with a shorter detour
                # without detours only chambers of the shard's type matter: skip the other digests
                res = deform_edge(E, M, t1, dg; seen_walls=detour == 0 ? cache : nothing,
                    want_digest=maxdetour == 0 ? (ch -> H_digest(ch.Gp) == hd) : nothing)
                res.status == :ok || continue
                nwalls += 1
                res.balanced || (unbalanced += 1)
                for a in res.anomalies
                    push!(anomalies, (id, "edge $t1: $a"))
                end
                for ch in res.chambers
                    maxdetour == 0 && ch.digest == 0 && continue     # other type (digest skipped)
                    inH = maxdetour == 0 ? true : H_digest(ch.Gp) == hd
                    dt = inH ? 0 : detour + 1
                    dt > maxdetour && continue
                    get(seen, ch.digest, typemax(Int)) <= dt && continue
                    seen[ch.digest] = dt
                    Mn = dtm_to_gluing(ch.Tp, ch.Gp, d)
                    row, info = node_row(Mn, g, ch.digest, depth + 1; inH=Int(inH), detour=dt)
                    viol = fd_property_violations(Mn, info)
                    isempty(viol) || push!(anomalies, (id, "FD property violations $viol in new node"))
                    push!(newrows, row)
                end
            end
        end
        with_transaction(db) do
            for row in newrows
                for r in DBInterface.execute(ins, row)
                    found += Int(r[1])
                end
            end
            for (id, _, _, _, _) in claimed
                DBInterface.execute(done, (id,))
            end
            for (id, a) in anomalies
                DBInterface.execute(anom, (id, a))
            end
        end
        processed += length(claimed)
        length(seen) > 5_000_000 && empty!(seen)
        if time() - tlast > progress_every
            tlast = time()
            n = [Int(r[1]) for r in DBInterface.execute(db, "SELECT count(*) FROM node WHERE inH=1")][1]
            DBInterface.execute(db, "INSERT INTO progress VALUES (?,?,?,?,?,?)", (tlast, me, processed, n, nwalls, unbalanced))
            println(io, "t=$(round(Int, tlast - t0))s processed $processed, shard nodes $n, ",
                "$(round(processed / (tlast - t0), digits=1)) nodes/s, walls $nwalls, unbalanced $unbalanced, ",
                "live heap $(round(Base.gc_live_bytes() / 2^30, digits=2)) GiB, maxrss $(round(Sys.maxrss() / 2^30, digits=2)) GiB")
            flush(io)
        end
    end
end


# ---------------------------------------------------------------------------------------------
# completion: seeding a closed shard with the full fibre over a point of its cone

meta_value(db, key) = (r = [String(x[1]) for x in DBInterface.execute(db, "SELECT value FROM meta WHERE key=?", (key,))];
    isempty(r) ? nothing : r[1])
set_meta!(db, key, value) = DBInterface.execute(db, "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", (key, string(value)))

const MAX_CERTIFY_DEGREE = 12    # constructive flip paths: any genus; lifting cost grows with C_{g/2}

"""
    finish_shard(dir, shard_id, rng; io) -> Symbol

Called by a worker that found the shard closed. If the shard was seeded with a full fibre it is
marked `complete` (:complete). Otherwise one worker (the one that moves the status from `open` to
`certifying`) lifts the fibre over a random point of C_H from the caterpillar, inserts the fibre
points as new frontier nodes and reopens the shard (:reopened); other workers get :busy. Shards of
degree > MAX_CERTIFY_DEGREE are marked `closed` (uncertified) (:closed).
"""
function finish_shard(dir::AbstractString, shard_id::Int, rng::AbstractRNG; io::IO=stdout)
    cat = open_catalog(dir)
    row = [(Int(r[1]), String(r[2]), bytes_digest(r[3]), String(r[4])) for r in
           DBInterface.execute(cat, "SELECT d, file, hdigest, status FROM shard WHERE id=?", (shard_id,))][1]
    d, rel, hd, status = row
    g = 2d - 2
    path = joinpath(dir, rel)
    db = open_db(path, SHARD_SCHEMA)
    n = [Int(r[1]) for r in DBInterface.execute(db, "SELECT count(*) FROM node WHERE inH=1")][1]
    open_or_claimed = [Int(r[1]) for r in DBInterface.execute(db, "SELECT count(*) FROM node WHERE state<2")][1]
    if open_or_claimed > 0
        close(db); close(cat)
        return :busy
    end
    if meta_value(db, "fibre_seeded") == "1"
        DBInterface.execute(cat, "UPDATE shard SET status='complete', closed_at=?, nodes=? WHERE id=?", (time(), n, shard_id))
        foreach(f -> rm(f; force=true), filter(f -> startswith(basename(f), "tm_walls_shard$(shard_id)_"), readdir("/dev/shm"; join=true)))
        println(io, "shard $shard_id COMPLETE with $n nodes (seeded with the full fibre)")
        close(db); close(cat)
        return :complete
    end
    if d > MAX_CERTIFY_DEGREE
        DBInterface.execute(cat, "UPDATE shard SET status='closed', closed_at=?, nodes=? WHERE id=? AND status IN ('open','closed')",
            (time(), n, shard_id))
        println(io, "shard $shard_id closed with $n nodes (not certified: degree $d)")
        close(db); close(cat)
        return :closed
    end
    got = [Int(r[1]) for r in DBInterface.execute(cat,
        "UPDATE shard SET status='certifying' WHERE id=? AND status IN ('open','closed') RETURNING id", (shard_id,))]
    close(cat)
    if isempty(got)
        close(db)
        return :busy
    end
    println(io, "shard $shard_id closed with $n nodes: lifting the fibre from the caterpillar")
    flush(io)
    close(db)
    added, t = seed_with_fibre!(dir, shard_id, rng; io)
    cat = open_catalog(dir)
    DBInterface.execute(cat, "UPDATE shard SET status='open' WHERE id=?", (shard_id,))
    close(cat)
    println(io, "$added new seed(s) added, shard reopened")
    flush(io)
    return :reopened
end

"""
    seed_with_fibre!(dir, shard_id, rng; io) -> (added, seconds)

Lift the full fibre over a random point of the shard's cone C_H from the caterpillar (along the
constructive flip path to the H of the shard's first node) and insert the fibre points as frontier
nodes. Marks the shard `fibre_seeded`, so that its next closure certifies it complete.
"""
function seed_with_fibre!(dir::AbstractString, shard_id::Int, rng::AbstractRNG; io::IO=stdout)
    cat = open_catalog(dir)
    d, rel, hd = [(Int(r[1]), String(r[2]), bytes_digest(r[3])) for r in
                  DBInterface.execute(cat, "SELECT d, file, hdigest FROM shard WHERE id=?", (shard_id,))][1]
    close(cat)
    g = 2d - 2
    db = open_db(joinpath(dir, rel), SHARD_SCHEMA)
    M1 = decode(first(DBInterface.execute(db, "SELECT datum FROM node WHERE inH=1 ORDER BY id LIMIT 1"))[1])
    nH, edges = H_edge_list(analyze_graph(M1))
    E = EngineA(g)
    pts, y, an = nothing, nothing, String[]
    t = @elapsed for attempt in 1:10
        try
            pts, _, y, an = lift_to_graph(E, nH, edges, rng)
            break
        catch e
            e isa NonGeneric || rethrow()
        end
    end
    pts === nothing && error("path lifting failed for shard $shard_id")
    s = fibre_sum(pts)
    s == catalan(g ÷ 2) || error("fibre sum $s ≠ C_$(g÷2) for shard $shard_id")
    all(H_digest(p.G) == hd for p in pts) || error("fibre points of the wrong type for shard $shard_id")
    isempty(an) || println(io, "path lifting anomalies: ", join(first(an, 5), " | "))
    ins = SQLite.Stmt(db, """INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour)
        VALUES (?,?,?,?,?,?,?,?,?,?) ON CONFLICT(digest) DO NOTHING RETURNING id""")
    added = 0
    with_transaction(db) do
        for p in pts
            row, _ = node_row(p.M, g, p.digest, 0)
            for _ in DBInterface.execute(ins, row)
                added += 1
            end
        end
        set_meta!(db, "fibre_seeded", 1)
        set_meta!(db, "fibre", "sum $(s), points $(length(pts)), mults $(sort([Int(p.mult) for p in pts])), y $(join(string.(y), ","))")
        set_meta!(db, "fibre_anomalies", length(an))
    end
    close(db)
    println(io, "shard $shard_id: fibre over a point of C_H has Σ|Mult| = $s with $(length(pts)) points, ",
        "mults $(sort([Int(p.mult) for p in pts])) ($(round(t, digits=1)) s); $added new")
    flush(io)
    return added, t
end

"""Closed shards that still need certification (status 'closed', degree ≤ MAX_CERTIFY_DEGREE)."""
function pending_certification(dir::AbstractString)
    cat = open_catalog(dir)
    r = [Int(x[1]) for x in DBInterface.execute(cat,
        "SELECT id FROM shard WHERE status='closed' AND d<=? ORDER BY d, id", (MAX_CERTIFY_DEGREE,))]
    close(cat)
    return r
end
