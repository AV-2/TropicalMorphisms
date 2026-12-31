# Derivation of types across faces, certified by volume (Part II, Section 6.1).
#
# A face of a type A is A/e for a non-loop edge e (one 4-valent vertex). Its three resolutions are A
# and the two flips of e. Every N wall of a chamber (engine_a.jl) lies on a face and has exactly one
# chamber of each resolution type, so computing the N walls of a complete type A on a face yields
# chambers of the other two types: an *export*. If the face is a bridge of the target type B, every
# chamber of B has a wall on it (bridge lemma: a bridge of H maps onto a single edge of T), so B is
# obtained completely from A (policy P1). Bridgeless types are filled from all their complete
# neighbours (policy P2). Completeness of a type is certified by the volume identity
#     Σ_c |Mult(c)| · n_c · |det A_c| / Π_j s_j(A_c) = Cat_{g/2},
# n_c = |Aut_E(H)| / |Aut_E(φ_c)| the number of labelled versions of the chamber.
#
# Bookkeeping lives in <dir>/typegraph.sqlite. The catalogue and the shard layout are unchanged; a
# derived shard has two extra tables, `vsum` (partial volume sums, one row per export job) and `nc`
# (labelled versions per node). Derived chambers are stored with state = 3 (never explored) and
# depth = 0. Catalogue status of a derived shard: 'deriving' → 'complete' (certified by volume) or
# 'partial' (waiting for more neighbours).

const TYPEGRAPH_SCHEMA = [
    "PRAGMA journal_mode=WAL",
    """CREATE TABLE IF NOT EXISTS type(id INTEGER PRIMARY KEY, g INTEGER, hdigest BLOB UNIQUE, edges TEXT,
        nbridges INTEGER, nloops INTEGER, autE INTEGER)""",
    # one row per (type, non-loop edge, flip): the partner type and whether the edge is a bridge in it
    """CREATE TABLE IF NOT EXISTS face(type INTEGER, edge INTEGER, k INTEGER, partner INTEGER,
        partner_bridge INTEGER, own_bridge INTEGER, fdigest BLOB, PRIMARY KEY(type, edge, k))""",
    "CREATE INDEX IF NOT EXISTS face_partner ON face(partner)",
    """CREATE TABLE IF NOT EXISTS target(type INTEGER PRIMARY KEY, shard INTEGER, policy TEXT, source INTEGER,
        status TEXT, created REAL, certified REAL)""",
    """CREATE TABLE IF NOT EXISTS face_done(type INTEGER, fdigest BLOB, source INTEGER, PRIMARY KEY(type, fdigest))""",
    """CREATE TABLE IF NOT EXISTS exported(shard INTEGER PRIMARY KEY, t REAL, njobs INTEGER, ntargets INTEGER)""",
    """CREATE TABLE IF NOT EXISTS job(id INTEGER PRIMARY KEY, source INTEGER, source_type INTEGER, plan TEXT,
        id_from INTEGER, id_to INTEGER, priority INTEGER, status TEXT, worker INTEGER, created REAL,
        started REAL, finished REAL, scanned INTEGER, walls INTEGER, found INTEGER, inserted INTEGER,
        cpu REAL, anomalies INTEGER)""",
    "CREATE INDEX IF NOT EXISTS job_status ON job(status, priority, id)",
    "CREATE TABLE IF NOT EXISTS job_target(job INTEGER, type INTEGER, PRIMARY KEY(job, type))",
    "CREATE INDEX IF NOT EXISTS job_target_type ON job_target(type)",
    """CREATE TABLE IF NOT EXISTS cert(shard INTEGER PRIMARY KEY, type INTEGER, n INTEGER, v TEXT, method TEXT,
        mults TEXT, t REAL)""",
    """CREATE TABLE IF NOT EXISTS archive(shard INTEGER PRIMARY KEY, type INTEGER, path TEXT, bytes INTEGER,
        n INTEGER, sha TEXT, t REAL)""",
    # walls on boundary faces per chamber, per complete shard: histogram "k:count,..." (k = number of such
    # walls), the minimum and the number of chambers with none (these could only be found by exploration)
    """CREATE TABLE IF NOT EXISTS nwall_stats(shard INTEGER PRIMARY KEY, type INTEGER, n INTEGER, hist TEXT,
        nmin INTEGER, zero INTEGER, t REAL)""",
    # incremental exports (P3): how far (node id) a source shard has exported a face type to a target type
    """CREATE TABLE IF NOT EXISTS export_mark(source INTEGER, target INTEGER, fdigest BLOB, last_id INTEGER,
        PRIMARY KEY(source, target, fdigest))""",
]

const DERIVED_SCHEMA = [
    "CREATE TABLE IF NOT EXISTS vsum(job INTEGER PRIMARY KEY, n INTEGER, v TEXT)",
    "CREATE TABLE IF NOT EXISTS nc(id INTEGER PRIMARY KEY, n INTEGER)",
    # walls of the chamber on boundary faces (a non-loop H-edge mapping onto a single edge of T)
    "CREATE TABLE IF NOT EXISTS nwall(id INTEGER PRIMARY KEY, n INTEGER)",
]

const VOLUME_PRECISION = 512
const VOLUME_TOLERANCE = 1e-60      # far below the smallest possible chamber weight (Ld)^(-m) ≈ 1e-52

function open_typegraph(dir::AbstractString)
    tg = open_db(joinpath(dir, "typegraph.sqlite"), TYPEGRAPH_SCHEMA)
    # lane: 0 one-shot exports of complete types (P1/P2), 1 incremental exports (P3)
    cols = [String(r[2]) for r in DBInterface.execute(tg, "PRAGMA table_info(job)")]
    "lane" in cols || _add_column(tg, "ALTER TABLE job ADD COLUMN lane INTEGER DEFAULT 0")
    # worker: pid of the finisher of a target in status 'finishing'
    cols = [String(r[2]) for r in DBInterface.execute(tg, "PRAGMA table_info(target)")]
    "worker" in cols || _add_column(tg, "ALTER TABLE target ADD COLUMN worker INTEGER")
    # allfaces: the source has exported to every neighbour across every face (leverage-first growth);
    # sources exported before this column existed get a backfill
    cols = [String(r[2]) for r in DBInterface.execute(tg, "PRAGMA table_info(exported)")]
    "allfaces" in cols || _add_column(tg, "ALTER TABLE exported ADD COLUMN allfaces INTEGER")
    DBInterface.execute(tg, "CREATE INDEX IF NOT EXISTS job_source ON job(source, plan)")
    return tg
end

const _NEIGHBOURS = Ref{Union{Nothing,Vector{Vector{Int}}}}(nothing)
"""The neighbour types of every type (the other resolutions of its faces), cached: the type graph is fixed."""
function type_neighbours(tg)
    if _NEIGHBOURS[] === nothing
        n = Int(only(_rows(tg, "SELECT max(id) AS n FROM type")).n)
        adj = [Int[] for _ in 1:n]
        for r in DBInterface.execute(tg, "SELECT DISTINCT type, partner FROM face")
            a, b = Int(r[1]), Int(r[2])
            a == b && continue
            push!(adj[a], b); push!(adj[b], a)
        end
        foreach(v -> unique!(sort!(v)), adj)
        _NEIGHBOURS[] = adj
    end
    return _NEIGHBOURS[]
end

"""Types that other machines have claimed or completed (table remote_claim, refreshed every few minutes by the
program that coordinates the machines, not included here): this machine's planners and finishers leave them alone,
so that no type is built twice."""
function remote_claimed(tg)
    isempty(_rows(tg, "SELECT name FROM sqlite_master WHERE type='table' AND name='remote_claim'")) && return Set{Int}()
    return Set(Int(r.type) for r in _rows(tg, "SELECT type FROM remote_claim"))
end
# several processes open the typegraph at once: a column added by another one meanwhile is fine
function _add_column(tg, q)
    try
        DBInterface.execute(tg, q)
    catch e
        occursin("duplicate column", sprint(showerror, e)) || rethrow()
    end
end
_stamp() = Libc.strftime("%H:%M:%S", time())
_rows(db, q, p=()) = [NamedTuple(r) for r in DBInterface.execute(db, q, p)]

# ------------------------------------------------------------------------------------------------
# the type graph

"""True if edge `e` of the multigraph (vertices 1:nH) is a bridge (not a loop)."""
function is_bridge(nH::Int, edges::Vector{Tuple{Int,Int}}, e::Int)
    a, b = edges[e]
    a == b && return false
    adj = [Int[] for _ in 1:nH]
    for (k, (x, y)) in enumerate(edges)
        k == e && continue
        push!(adj[x], y); push!(adj[y], x)
    end
    seen = falses(nH); seen[a] = true; st = [a]
    while !isempty(st)
        x = pop!(st)
        for y in adj[x]
            seen[y] || (seen[y] = true; push!(st, y))
        end
    end
    return !seen[b]
end

"""The face H/e: contract the non-loop edge e (its second end is merged into the first)."""
function contract_edge(nH::Int, edges::Vector{Tuple{Int,Int}}, e::Int)
    u, v = edges[e]
    relabel(x) = (y = x == v ? u : x; y > v ? y - 1 : y)
    uu = relabel(u)
    out = Tuple{Int,Int}[]
    for (k, (a, b)) in enumerate(edges)
        k == e && continue
        push!(out, (relabel(a), relabel(b)))
    end
    return nH - 1, out, uu
end

"""
    build_typegraph!(dir, types, g)

Fill the `type` and `face` tables of <dir>/typegraph.sqlite from the list of all trivalent types of
genus g (edge lists on vertices 1:2g-2), e.g. data/types_g8.jls.
"""
function build_typegraph!(dir::AbstractString, types::Vector{Vector{Tuple{Int,Int}}}, g::Int; io::IO=stdout)
    nH = 2g - 2
    td(e) = canonize(multigraph(nH, e)).digest
    dig = [td(e) for e in types]
    idx = Dict(d => i for (i, d) in enumerate(dig))
    length(idx) == length(types) || error("duplicate types in the list")
    tg = open_typegraph(dir)
    with_transaction(tg) do
        for (i, edges) in enumerate(types)
            br = [is_bridge(nH, edges, e) for e in eachindex(edges)]
            autE = length(edge_automorphisms(nH, edges))
            DBInterface.execute(tg, "INSERT OR REPLACE INTO type(id, g, hdigest, edges, nbridges, nloops, autE) VALUES (?,?,?,?,?,?,?)",
                (i, g, digest_bytes(dig[i]), string(edges), count(br), count(x -> x[1] == x[2], edges), autE))
            for e in eachindex(edges)
                edges[e][1] == edges[e][2] && continue
                nf, fe, _ = contract_edge(nH, edges, e)
                fd = canonize(multigraph(nf, fe)).digest
                for (k, f) in enumerate(flips(edges, e))
                    pe = apply_flip(edges, f)
                    j = idx[td(pe)]
                    DBInterface.execute(tg, "INSERT OR REPLACE INTO face(type, edge, k, partner, partner_bridge, own_bridge, fdigest) VALUES (?,?,?,?,?,?,?)",
                        (i, e, k, j, Int(is_bridge(nH, pe, e)), Int(br[e]), digest_bytes(fd)))
                end
            end
        end
    end
    n = only(_rows(tg, "SELECT count(*) AS n FROM face")).n
    println(io, "type graph: $(length(types)) types of genus $g, $n face rows")
    close(tg)
end

parse_edges(s::AbstractString) = [(parse(Int, m[1]), parse(Int, m[2])) for m in eachmatch(r"\((\d+), (\d+)\)", s)]

# ------------------------------------------------------------------------------------------------
# chamber weights for the volume certificate

"""
    aut_edge_order(M, G) -> Int

|Aut_E(φ)|: the order of the group of permutations of the edges of H induced by the automorphisms of
the morphism (generators from the canonization of the reduced morphism graph X(φ) of this process's digest
version: nauty on X(φ), or Traces on X(φ) without T-edge nodes).
"""
function aut_edge_order(M::TreeLike, G::GGraph)
    if DIGEST_VERSION[] == 2
        X, gv, ge = morphism_graph_v2(M, G)
        c = canonize_v2(X; generators=true)
        b2 = M.nv + length(gv)
    else
        X, gv, ge = morphism_graph(M, G; reduced=true)
        c = canonize(X; generators=true)
        b2 = M.nv + M.ne + length(gv)
    end
    isempty(c.generators) && return 1
    roe = zeros(Int, G.nEG)
    for (i, h) in enumerate(G.hedges), e in h.path
        roe[e] = i
    end
    nE = length(G.hedges)
    gens = Vector{Int}[]
    for γ in c.generators
        σ = zeros(Int, nE)
        for (k, e) in enumerate(ge)
            r = roe[e]
            r == 0 && continue
            e2 = ge[γ[b2+k]-b2]
            σ[r] = roe[e2]
        end
        sort(σ) == 1:nE || error("automorphism does not permute the edges of H")
        push!(gens, σ)
    end
    id = collect(1:nE)
    group = Set([id]); frontier = [id]
    while !isempty(frontier)
        σ = pop!(frontier)
        for γ in gens
            τ = γ[σ]
            τ in group || (push!(group, τ); push!(frontier, τ))
        end
    end
    return length(group)
end

"""
    chamber_weight(info, n) -> BigFloat

w = |Mult| · n · |det A| / Π_j s_j(A) = |Mult| · n · |det B| · L^m / (D · Π_j σ_j), where B = diag(ds)·A
is the row-scaled integer matrix of `info`, D = Π ds and σ_j = Σ_e B[e,j]·(L/ds_e) = L·s_j(A).
"""
function chamber_weight(info::FDInfo, n::Integer; L::Int)
    B, ds = info.B, info.ds
    m = size(B, 2)
    num = big(abs(info.mult)) * n * big(abs(info.detB)) * big(L)^m
    den = prod(big, ds; init=big(1))
    for j in 1:m
        σ = 0
        for e in axes(B, 1)
            σ += B[e, j] * (L ÷ ds[e])
        end
        σ > 0 || error("zero column sum")
        den *= σ
    end
    return setprecision(BigFloat, VOLUME_PRECISION) do
        BigFloat(num) / BigFloat(den)
    end
end

"""
    boundary_wall_count(info) -> Int

Walls of the chamber on boundary faces: rows of its edge-length matrix (non-loop edges of H) with a
single nonzero entry — shrinking that edge of T collapses the H-edge and the source changes type.
"""
function boundary_wall_count(info::FDInfo)
    k = 0
    for (i, h) in enumerate(info.G.hedges)
        h.x == h.y && continue
        nz = 0
        for j in axes(info.B, 2)
            info.B[i, j] != 0 && (nz += 1)
        end
        nz == 1 && (k += 1)
    end
    return k
end

"""
Record the certificate of a target whose volume is Cat_{g/2}: catalogue and target 'complete', a `cert`
row (n = the exact number of chambers, the volume, the method, the |Mult| histogram).
"""
function _certify!(tg, cat, db, t::Int, shard::Int, policy::AbstractString, V; io::IO=stdout)
    n = only(_rows(db, "SELECT count(*) AS n FROM node")).n
    mults = join(["$(r.mult):$(r.c)" for r in _rows(db, "SELECT mult, count(*) AS c FROM node GROUP BY mult ORDER BY mult")], ",")
    DBInterface.execute(cat, "UPDATE shard SET status='complete', closed_at=?, nodes=? WHERE id=?", (time(), n, shard))
    DBInterface.execute(tg, "UPDATE target SET status='complete', certified=?, worker=NULL WHERE type=?", (time(), t))
    DBInterface.execute(tg, "INSERT OR REPLACE INTO cert(shard, type, n, v, method, mults, t) VALUES (?,?,?,?,?,?,?)",
        (shard, t, n, string(V), "volume/" * policy, mults, time()))
    println(io, "$(_stamp()) shard $shard (type $t, $policy) CERTIFIED complete by volume: $n chambers, |Mult| $mults")
    flush(io)
end

"""Sum of the partial volume sums of a derived shard (BigFloat, 512 bits)."""
function shard_volume(db)
    setprecision(BigFloat, VOLUME_PRECISION) do
        s = BigFloat(0)
        n = 0
        for r in DBInterface.execute(db, "SELECT n, v FROM vsum")
            s += parse(BigFloat, String(r[2])); n += Int(r[1])
        end
        return s, n
    end
end

# ------------------------------------------------------------------------------------------------
# targets, planning and certification

"""The type id of each catalogued shard of degree d, and the shard (id, status, file) of each type."""
function catalog_types(dir::AbstractString, tg, d::Int)
    byhd = Dict(bytes_digest(r.hdigest) => Int(r.id) for r in _rows(tg, "SELECT id, hdigest FROM type"))
    cat = open_catalog(dir)
    sh = Dict{Int,NamedTuple}()
    for r in _rows(cat, "SELECT id, status, file, hdigest FROM shard WHERE d=?", (d,))
        t = get(byhd, bytes_digest(r.hdigest), 0)
        t == 0 && continue
        sh[t] = (shard=Int(r.id), status=String(r.status), file=String(r.file))
    end
    close(cat)
    return sh
end

"""Create the derived shard of type `t` (catalogue status 'deriving') and its target row."""
function ensure_target!(dir::AbstractString, tg, t::Int, policy::AbstractString, source::Int, d::Int)
    r = _rows(tg, "SELECT shard, status FROM target WHERE type=?", (t,))
    if !isempty(r)
        st = String(r[1].status)
        if st in ("partial", "deriving")
            DBInterface.execute(tg, "UPDATE target SET status='deriving' WHERE type=?", (t,))
            cat = open_catalog(dir)
            DBInterface.execute(cat, "UPDATE shard SET status='deriving' WHERE id=?", (r[1].shard,))
            close(cat)
        end
        return Int(r[1].shard)
    end
    ty = only(_rows(tg, "SELECT hdigest, edges, g FROM type WHERE id=?", (t,)))
    g = Int(ty.g)
    hd = bytes_digest(ty.hdigest)
    hex = string(hd, base=16, pad=32)
    rel = joinpath("d$d", "$hex.sqlite")
    cat = open_catalog(dir)
    sid = with_transaction(cat) do
        x = _rows(cat, "SELECT id, status FROM shard WHERE d=? AND hdigest=?", (d, digest_bytes(hd)))
        if !isempty(x)
            # a derived shard left without its target row (planning interrupted): adopt it
            String(x[1].status) in ("deriving", "partial") || error("type $t is already catalogued as shard $(x[1].id)")
            return Int(x[1].id)
        end
        DBInterface.execute(cat, "INSERT INTO shard(d, g, hdigest, hedges, file, status, created, nodes) VALUES (?,?,?,?,?,?,?,?)",
            (d, g, digest_bytes(hd), String(ty.edges), rel, "deriving", time(), 0))
        SQLite.last_insert_rowid(cat)
    end
    close(cat)
    mkpath(joinpath(dir, "d$d"))
    db = open_db(joinpath(dir, rel), vcat(SHARD_SCHEMA, DERIVED_SCHEMA))
    for (k, v) in (("d", d), ("g", g), ("hdigest", hex), ("hedges", String(ty.edges)), ("nH", 2g - 2),
                   ("derived", 1), ("type", t), ("policy", policy))
        DBInterface.execute(db, "INSERT OR REPLACE INTO meta(key, value) VALUES (?, ?)", (k, string(v)))
    end
    close(db)
    DBInterface.execute(tg, "INSERT INTO target(type, shard, policy, source, status, created) VALUES (?,?,?,?,?,?)",
        (t, sid, policy, source, "deriving", time()))
    return Int(sid)
end

"""
    plan_exports!(dir; d=5, chunk=40_000, io) -> number of jobs created

For every complete shard of degree d that has not exported yet: the faces of its type that lead to
targets — P1: a type for which the face is a bridge (one source per target); P2: a bridgeless type
(one source per (target, face type)). Types with a shard that is not derived (explored) are not
targets. Creates the target shards and export jobs over chunks of the source's node ids.
"""
function plan_exports!(dir::AbstractString; d::Int=5, chunk::Int=40_000, io::IO=stdout)
    tg = open_typegraph(dir)
    njobs = 0
    sh = catalog_types(dir, tg, d)
    nbr = Dict(Int(r.id) => Int(r.nbridges) for r in _rows(tg, "SELECT id, nbridges FROM type"))
    targets = Dict(Int(r.type) => (policy=String(r.policy), status=String(r.status)) for r in _rows(tg, "SELECT type, policy, status FROM target"))
    exported = Set(Int(r.shard) for r in _rows(tg, "SELECT shard FROM exported"))
    exported_all = Set(Int(r.shard) for r in _rows(tg, "SELECT shard FROM exported WHERE allfaces = 1"))
    remote = remote_claimed(tg)
    # a source exported before the column allfaces existed gets a backfill: its faces to bridged non-P1 neighbours
    # (a complete shard whose live file was deleted after archiving has exported to all its neighbours before; it is
    # never a source again)
    sources = [(t, s) for (t, s) in sh if s.status == "complete" && !(s.shard in exported_all) && isfile(joinpath(dir, s.file))]
    sizes = Dict{Int,Int}()
    for (t, s) in sources
        db = SQLite.DB("file:$(joinpath(dir, s.file))?mode=ro")
        sizes[s.shard] = coalesce(only(_rows(db, "SELECT max(id) AS n FROM node")).n, 0)
        close(db)
    end
    sort!(sources; by=x -> sizes[x[2].shard])
    for (A, s) in sources
        plan = Dict{Int,Set{Int}}()
        policies = Set{String}()
        backfill = s.shard in exported
        with_transaction(tg) do
            faces = _rows(tg, "SELECT edge, partner, partner_bridge, fdigest FROM face WHERE type=?", (A,))
            # pass 1: the targets of this source. P1: a type for which one of these faces is a bridge and
            # that is not a target yet; P2: a bridgeless type, with the face types not exported to it yet
            assigned = Dict{Int,String}()
            newfaces = Dict{Int,Set{Vector{UInt8}}}()
            for f in faces
                B = Int(f.partner)
                B in remote && continue                            # another machine builds it
                if haskey(sh, B)
                    st = sh[B].status
                    st == "complete" && continue
                    st in ("deriving", "partial") || continue        # explored, or being explored
                end
                if f.partner_bridge == 1
                    backfill && continue                              # done at the first export
                    # a P2/P3/R target is taken over: one export from a complete partner across a bridge face
                    # gives all of it
                    (!haskey(targets, B) || targets[B].policy != "P1" || get(assigned, B, "") == "P1") && (assigned[B] = "P1")
                elseif get(assigned, B, "") != "P1" && !(haskey(targets, B) && targets[B].policy == "P1")
                    # P2: every other neighbour — bridgeless, or (leverage-first growth) bridged
                    # across a face that is not one of its bridges — one export per face type not covered yet
                    fd = Vector{UInt8}(f.fdigest)
                    fd in get(newfaces, B, Set{Vector{UInt8}}()) && continue
                    isempty(_rows(tg, "SELECT 1 AS x FROM face_done WHERE type=? AND fdigest=?", (B, fd))) || continue
                    push!(get!(newfaces, B, Set{Vector{UInt8}}()), fd)
                    assigned[B] = "P2"
                end
            end
            # pass 2: every edge of the source type leading to a target under its policy (edges in one
            # orbit of Aut(H) all lead to the same targets; the canonical labelling of a chamber may map
            # its wall to any of them)
            for f in faces
                B = Int(f.partner)
                pol = get(assigned, B, "")
                pol == "" && continue
                pol == "P1" ? (f.partner_bridge == 1 || continue) : (Vector{UInt8}(f.fdigest) in newfaces[B] || continue)
                push!(get!(plan, Int(f.edge), Set{Int}()), B)
                push!(policies, pol)
            end
            for (B, pol) in assigned
                sid = ensure_target!(dir, tg, B, pol, s.shard, d)
                pol == "P1" && DBInterface.execute(tg, "UPDATE target SET policy='P1', source=? WHERE type=?", (s.shard, B))
                targets[B] = (policy=pol, status="deriving")
                sh[B] = (shard=sid, status="deriving", file="")
            end
            for (B, fds) in newfaces, fd in fds
                DBInterface.execute(tg, "INSERT OR IGNORE INTO face_done(type, fdigest, source) VALUES (?,?,?)", (B, fd, s.shard))
            end
            ptxt = join(["$e:" * join(sort(collect(ts)), ",") for (e, ts) in sort(collect(plan); by=first)], ";")
            n = sizes[s.shard]
            nj = 0
            if !isempty(plan)
                for a in 1:chunk:n
                    b = min(n, a + chunk - 1)
                    DBInterface.execute(tg, """INSERT INTO job(source, source_type, plan, id_from, id_to, priority, status, created)
                        VALUES (?,?,?,?,?,?,?,?)""", (s.shard, A, ptxt, a, b, "P1" in policies ? 0 : 1, "pending", time()))
                    jid = SQLite.last_insert_rowid(tg)
                    for t in union(values(plan)...)
                        DBInterface.execute(tg, "INSERT OR IGNORE INTO job_target(job, type) VALUES (?,?)", (jid, t))
                    end
                    nj += 1
                end
            end
            nt = isempty(plan) ? 0 : length(union(values(plan)...))
            if backfill
                DBInterface.execute(tg, "UPDATE exported SET njobs = njobs + ?, ntargets = ntargets + ?, allfaces = 1 WHERE shard=?",
                    (nj, nt, s.shard))
            else
                DBInterface.execute(tg, "INSERT INTO exported(shard, t, njobs, ntargets, allfaces) VALUES (?,?,?,?,1)",
                    (s.shard, time(), nj, nt))
            end
            njobs += nj
        end
        isempty(plan) || println(io, "$(_stamp()) planned $(backfill ? "backfill " : "")export of shard $(s.shard) (type $A, $(sizes[s.shard]) chambers): ",
            "$(length(union(values(plan)...))) targets ($(join(sort(collect(policies)), "+"))), $(cld(sizes[s.shard], chunk)) jobs")
    end
    close(tg)
    return njobs
end

"""
    plan_incremental!(dir; d=5, chunk=40_000, min_new=2_000, maxjobs=300, io) -> number of jobs created

Incremental exports (P3), planned per **target**, closest to completion first: for
an incomplete type B that is neither explored nor taken over by P1, every face type of B not yet covered
by a complete source is exported from each other resolution A that has a shard with chambers added since
its last export to B (`export_mark`) — derived (complete or not), complete, or being explored. A source
need not be complete: every chamber found through a wall is a genuine chamber of B, and B is certified
by its volume. Every other eligible target that A reaches across any of its faces, with its export from
A at the same id, rides along on the same scan. At most `maxjobs` incremental jobs are pending at a time.
"""
function plan_incremental!(dir::AbstractString; d::Int=5, chunk::Int=40_000, min_new::Int=2_000, maxjobs::Int=300,
    maxcore::Int=40, io::IO=stdout)
    tg = open_typegraph(dir)
    # lane 1: incremental exports; lane 2: those whose target is a bridgeless P3 type (the bridgeless core,
    # with its own budget and its own worker so that it starts at once)
    budget = Dict(l => (l == 1 ? maxjobs : maxcore) -
                       only(_rows(tg, "SELECT count(*) AS n FROM job WHERE status='pending' AND lane=?", (l,))).n for l in (1, 2))
    if all(<=(0), values(budget))
        close(tg)
        return 0
    end
    nbr = Dict(Int(r.id) => Int(r.nbridges) for r in _rows(tg, "SELECT id, nbridges FROM type"))
    sh = catalog_types(dir, tg, d)
    targets = Dict(Int(r.type) => (policy=String(r.policy), status=String(r.status), shard=Int(r.shard))
                   for r in _rows(tg, "SELECT type, policy, status, shard FROM target"))
    # leverage-first growth: only targets on the frontier of the complete region (at least one
    # complete neighbour), and no new targets: those come from the exports of complete types (plan_exports!)
    adj = type_neighbours(tg)
    complete = Set(t for (t, s) in sh if s.status == "complete")
    remote = remote_claimed(tg)
    eligible(B) = haskey(targets, B) && targets[B].status in ("deriving", "partial") && targets[B].policy != "P1" &&
                  any(in(complete), adj[B]) && !(B in remote)
    done = Set((Int(r.type), Vector{UInt8}(r.fdigest)) for r in _rows(tg, "SELECT type, fdigest FROM face_done"))
    marks = Dict((Int(r.source), Int(r.target), Vector{UInt8}(r.fdigest)) => Int(r.last_id)
                 for r in _rows(tg, "SELECT source, target, fdigest, last_id FROM export_mark"))
    sizes = Dict{Int,Int}()
    function size_of(s)
        get!(sizes, s.shard) do
            db = SQLite.DB("file:$(joinpath(dir, s.file))?mode=ro")
            SQLite.busy_timeout(db, 60_000)
            n = coalesce(only(_rows(db, "SELECT max(id) AS n FROM node")).n, 0)
            close(db)
            n
        end
    end
    # targets by volume found, largest first
    cand = Tuple{Float64,Int}[]
    for (B, t) in targets
        eligible(B) || continue
        s = sh[B]
        db = SQLite.DB("file:$(joinpath(dir, s.file))?mode=ro")
        SQLite.busy_timeout(db, 60_000)
        v = setprecision(BigFloat, VOLUME_PRECISION) do
            sum((parse(BigFloat, String(r[1])) for r in DBInterface.execute(db, "SELECT v FROM vsum")); init=BigFloat(0))
        end
        close(db)
        push!(cand, (Float64(v), B))
    end
    sort!(cand; rev=true)
    facecache = Dict{Int,Vector{Any}}()
    faces_of(A) = get!(() -> _rows(tg, "SELECT edge, partner, fdigest FROM face WHERE type=?", (A,)), facecache, A)
    njobs = 0
    for (v, B) in cand
        all(<=(0), values(budget)) && break
        lane = nbr[B] == 0 && targets[B].policy == "P3" ? 2 : 1
        budget[lane] <= 0 && continue
        groups = Dict{Tuple{Int,Vector{UInt8}},Vector{Int}}()     # (A, face type) => edges of A
        for r in _rows(tg, "SELECT type, edge, fdigest FROM face WHERE partner=?", (B,))
            push!(get!(groups, (Int(r.type), Vector{UInt8}(r.fdigest)), Int[]), Int(r.edge))
        end
        for ((A, fd), edges) in groups
            budget[lane] <= 0 && break
            (B, fd) in done && continue
            haskey(sh, A) || continue                          # no chambers of A yet
            sA = sh[A]
            isfile(joinpath(dir, sA.file)) || continue         # complete, live file deleted after archiving
            nA = size_of(sA)
            last = get(marks, (sA.shard, B, fd), 0)
            (nA - last >= min_new || (sA.status == "complete" && nA > last)) || continue
            plan = Dict(e => Set([B]) for e in edges)
            riders = Tuple{Int,Vector{UInt8}}[(B, fd)]
            # the scan of A's new chambers serves every eligible target across any face of A whose
            # export from A stands at the same id (no range is exported twice)
            for f in faces_of(A)
                e = Int(f.edge); C = Int(f.partner); fdc = Vector{UInt8}(f.fdigest)
                (C, fdc) == (B, fd) && continue
                (eligible(C) && !((C, fdc) in done) && get(marks, (sA.shard, C, fdc), 0) == last) || continue
                push!(get!(plan, e, Set{Int}()), C); push!(riders, (C, fdc))
            end
            with_transaction(tg) do
                for (T, _) in unique(riders)
                    haskey(targets, T) && continue
                    sid = ensure_target!(dir, tg, T, "P3", sA.shard, d)
                    hd = bytes_digest(only(_rows(tg, "SELECT hdigest FROM type WHERE id=?", (T,))).hdigest)
                    sh[T] = (shard=sid, status="deriving", file=joinpath("d$d", string(hd, base=16, pad=32) * ".sqlite"))
                    targets[T] = (policy="P3", status="deriving", shard=sid)
                end
                ptxt = join(["$e:" * join(sort(collect(ts)), ",") for (e, ts) in sort(collect(plan); by=first)], ";")
                tset = union(values(plan)...)
                for a in (last + 1):chunk:nA
                    b = min(nA, a + chunk - 1)
                    DBInterface.execute(tg, """INSERT INTO job(source, source_type, plan, id_from, id_to, priority, status, created, lane)
                        VALUES (?,?,?,?,?,?,?,?,?)""", (sA.shard, A, ptxt, a, b, 2, "pending", time(), lane))
                    jid = SQLite.last_insert_rowid(tg)
                    for t in tset
                        DBInterface.execute(tg, "INSERT OR IGNORE INTO job_target(job, type) VALUES (?,?)", (jid, t))
                    end
                    njobs += 1; budget[lane] -= 1
                end
                for (T, f2) in unique(riders)
                    DBInterface.execute(tg, "INSERT OR REPLACE INTO export_mark(source, target, fdigest, last_id) VALUES (?,?,?,?)",
                        (sA.shard, T, f2, nA))
                    marks[(sA.shard, T, f2)] = nA
                    if sA.status == "complete"
                        DBInterface.execute(tg, "INSERT OR IGNORE INTO face_done(type, fdigest, source) VALUES (?,?,?)", (T, f2, sA.shard))
                        push!(done, (T, f2))
                    end
                end
            end
            println(io, "$(_stamp()) incremental export (lane $lane) to type $B ($(round(100v / 14, digits=2)) %): from shard $(sA.shard) ",
                "(type $A, $(sA.status)), ids $(last + 1)-$nA, $(length(unique(first.(riders)))) target(s)")
        end
    end
    close(tg)
    return njobs
end

"""
    seed_explored_neighbours!(dir; d=5, bridgeless_only=true, io) -> number of targets created

Transfer targets (P3) for the neighbours across boundary faces of the explored shards (catalogue status
'open': being explored, or left half-explored), bridgeless ones only by default (the expensive core).
Every boundary wall of an explored shard has one chamber of each
resolution type, so its chambers already determine part of these neighbours; the incremental planner then
exports them, and keeps exporting as exploration adds chambers.
"""
function seed_explored_neighbours!(dir::AbstractString; d::Int=5, bridgeless_only::Bool=true, io::IO=stdout)
    tg = open_typegraph(dir)
    sh = catalog_types(dir, tg, d)
    nbr = Dict(Int(r.id) => Int(r.nbridges) for r in _rows(tg, "SELECT id, nbridges FROM type"))
    created = 0
    for (A, s) in collect(sh)
        s.status == "open" || continue
        for r in _rows(tg, "SELECT DISTINCT partner FROM face WHERE type=?", (A,))
            B = Int(r.partner)
            (B == A || haskey(sh, B)) && continue
            bridgeless_only && nbr[B] != 0 && continue
            sid = with_transaction(() -> ensure_target!(dir, tg, B, "P3", s.shard, d), tg)
            sh[B] = (shard=sid, status="deriving", file="")
            created += 1
        end
    end
    created > 0 && println(io, "$(_stamp()) seeded $created bridgeless neighbours of explored shards as transfer targets")
    close(tg)
    return created
end

"""
    certify_targets!(dir; d=5, io) -> number of newly certified targets

Targets without pending or running jobs: volume = Cat_{g/2} → certified complete (catalogue
'complete'); less → 'partial' (waiting for more neighbours; a P1 target is an anomaly); more → 'error'.
"""
function certify_targets!(dir::AbstractString; d::Int=5, io::IO=stdout)
    tg = open_typegraph(dir)
    cat = open_catalog(dir)
    ncert = 0
    for t in _rows(tg, """SELECT t.type, t.shard, t.policy, t.status, EXISTS (SELECT 1 FROM job_target jt JOIN job j
            ON j.id = jt.job WHERE jt.type = t.type AND j.status IN ('pending', 'running')) AS busy
            FROM target t WHERE t.status IN ('deriving', 'partial')""")
        file = only(_rows(cat, "SELECT file, g FROM shard WHERE id=?", (t.shard,)))
        db = open_db(joinpath(dir, file.file), vcat(SHARD_SCHEMA, DERIVED_SCHEMA))
        # nv: chambers inserted by the jobs (all of a transferred shard's chambers). count(*) scans the whole
        # shard (2.5 s at 2.3 M chambers): only for a certification
        V, nv = shard_volume(db)
        C = catalan(Int(file.g) ÷ 2)
        stamp = _stamp()
        if t.busy == 1 && V < C && abs(V - C) >= VOLUME_TOLERANCE
            close(db)
            continue                                   # more chambers may still come
        end
        n = nv
        if abs(V - C) < VOLUME_TOLERANCE
            _certify!(tg, cat, db, Int(t.type), Int(t.shard), String(t.policy), V; io)
            ncert += 1
        elseif V > C
            DBInterface.execute(tg, "UPDATE target SET status='error' WHERE type=?", (t.type,))
            println(io, "$stamp ANOMALY shard $(t.shard) (type $(t.type)): volume $(Float64(V)) > $C with $n chambers")
        elseif t.status != "partial"
            # only from 'deriving': the row was read at the start of the pass, and the type may have been handed over
            # to another machine since
            DBInterface.execute(tg, "UPDATE target SET status='partial' WHERE type=? AND status='deriving'", (t.type,))
            DBInterface.execute(cat, "UPDATE shard SET status='partial', nodes=? WHERE id=? AND status='deriving'", (n, t.shard))
            println(io, "$stamp shard $(t.shard) (type $(t.type), $(t.policy)) partial: $n chambers, volume $(round(Float64(V) / C * 100, digits=3)) %",
                t.policy == "P1" ? "  ANOMALY: a P1 target should be complete" : "")
        end
        close(db)
    end
    # a complete target leaves the pending jobs that still list it (planned while it was incomplete): its chambers are
    # all known (the volume certificate), and the job would only look them up.
    # Driven from the pending jobs through the indexes: written as `job IN (…) AND type IN (…)` SQLite probed every
    # (pending job, complete type) pair, 80 s a pass with 47,000 pending jobs and 13,700 complete types, all of it
    # inside the write lock; this form takes 0.14 s
    DBInterface.execute(tg, """DELETE FROM job_target WHERE rowid IN (SELECT jt.rowid FROM job j JOIN job_target jt
        ON jt.job = j.id JOIN target t ON t.type = jt.type WHERE j.status = 'pending' AND t.status = 'complete')""")
    DBInterface.execute(tg, """UPDATE job SET status='skipped' WHERE status='pending' AND NOT EXISTS (SELECT 1 FROM
        job_target jt JOIN target t ON t.type = jt.type WHERE jt.job = job.id AND t.status != 'complete')""")
    close(cat); close(tg)
    return ncert
end

# ------------------------------------------------------------------------------------------------
# walls: multiplicities and notable walls (is there a limit — a wall —
# whose multiplicity is the degree Cat_{g/2}?). Every wall the transfer and the finishers compute anyway is
# classified; nothing is recomputed. Multiplicity (the engine's balancing): a T wall's = the sum of |Mult| over
# its adjacent chambers of one sign; an N wall's = the sum over the chambers of one resolution type (the
# common |Mult| times the chambers per type). Shape: "p,q" chambers per sign (T), "a,b,c" per resolution
# type (N). <dir>/walls_notable.sqlite: wall_hist(d, type, kind, mult, shape, n) counts wall computations by
# the type whose chamber computed them (an N wall can be counted from each of its three types), and
# notable_wall holds every wall of multiplicity >= 3 or with >= 3 chambers per resolution type, with its
# limit datum and adjacent chambers. Full censuses at genus 4 and 6: scripts/wall_census.jl.

const WALL_SCHEMA = [
    "PRAGMA journal_mode=WAL",
    """CREATE TABLE IF NOT EXISTS wall_hist(d INTEGER, type INTEGER, kind TEXT, mult INTEGER, shape TEXT, n INTEGER,
        PRIMARY KEY(d, type, kind, mult, shape))""",
    """CREATE TABLE IF NOT EXISTS notable_wall(digest BLOB PRIMARY KEY, d INTEGER, kind TEXT, mult INTEGER, shape TEXT,
        nch INTEGER, valw INTEGER, label TEXT, datum BLOB, chambers TEXT, from_type INTEGER, edge INTEGER, t REAL,
        digest_version INTEGER DEFAULT 1)""",
]

# older walls_notable.sqlite files lack the digest_version column
function _ensure_wall_version_column(db)
    cols = [String(r[2]) for r in DBInterface.execute(db, "PRAGMA table_info(notable_wall)")]
    "digest_version" in cols || DBInterface.execute(db, "ALTER TABLE notable_wall ADD COLUMN digest_version INTEGER DEFAULT 1")
    return
end

mutable struct WallRecorder
    dir::String
    d::Int
    type::Int
    hist::Dict{Tuple{String,Int,String},Int}
    notable::Vector{Any}
    last::Float64
    failed::Bool
end
WallRecorder(dir::AbstractString, d::Integer, t::Integer) =
    WallRecorder(String(dir), Int(d), Int(t), Dict{Tuple{String,Int,String},Int}(), Any[], time(), false)

"""(kind, multiplicity, shape) of a computed wall (see above)."""
function wall_stats(res)
    k = res.wall.kind
    if k == :N
        tc = [count(c -> c.ctype == j, res.uniq) for j in 1:3]
        return "N", Int(sum((abs(c.mult) for c in res.uniq if c.ctype == 1); init=Int128(0))), join(tc, ",")
    elseif k == :T
        p = count(c -> c.sign > 0, res.uniq); q = count(c -> c.sign < 0, res.uniq)
        return "T", Int(sum((abs(c.mult) for c in res.uniq if c.sign > 0); init=Int128(0))), "$p,$q"
    end
    return String(k), 0, "?"
end

"""Count a wall just computed (status :ok) and keep it if notable; never lets an error reach the caller."""
function record_wall!(R::WallRecorder, res, edge::Integer)
    R.failed && return
    try
        k, m, shape = wall_stats(res)
        key = (k, m, shape)
        R.hist[key] = get(R.hist, key, 0) + 1
        big = k == "N" && maximum(parse.(Int, split(shape, ","))) >= 3
        if m >= 3 || big
            chs = join(["$(string(c.digest, base=16)):$(c.ctype):$(c.sign):$(c.mult)" for c in res.uniq], ";")
            push!(R.notable, (digest_bytes(res.wall_digest), R.d, k, m, shape, length(res.uniq), res.valw,
                string(res.wall.label), encode(res.wall.M0), chs, R.type, Int(edge), time(), DIGEST_VERSION[]))
        end
        time() - R.last > 120 && flush_walls!(R)
    catch e
        R.failed = true
        @warn "wall recording disabled for this process" exception = e
    end
    return
end

function flush_walls!(R::WallRecorder)
    (isempty(R.hist) && isempty(R.notable)) || R.failed || try
        db = open_db(joinpath(R.dir, "walls_notable.sqlite"), WALL_SCHEMA)
        SQLite.busy_timeout(db, 60_000)
        _ensure_wall_version_column(db)
        with_transaction(db) do
            for x in R.notable
                DBInterface.execute(db, """INSERT OR IGNORE INTO notable_wall(digest, d, kind, mult, shape, nch, valw, label,
                    datum, chambers, from_type, edge, t, digest_version) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)""", x)
            end
            for ((k, m, sh), n) in R.hist
                DBInterface.execute(db, """INSERT INTO wall_hist(d, type, kind, mult, shape, n) VALUES (?,?,?,?,?,?)
                    ON CONFLICT(d, type, kind, mult, shape) DO UPDATE SET n = n + excluded.n""", (R.d, R.type, k, m, sh, n))
            end
        end
        close(db)
        empty!(R.hist); empty!(R.notable)
    catch e
        R.failed = true
        @warn "wall recording disabled for this process" exception = e
    end
    R.last = time()
    return
end

# ------------------------------------------------------------------------------------------------
# export jobs

"""Claim the next pending job (atomically), or nothing."""
function claim_job!(tg; lane::Int=0)
    r = _rows(tg, """UPDATE job SET status='running', worker=?, started=? WHERE id =
        (SELECT id FROM job WHERE status='pending' ORDER BY (coalesce(lane, 0) != ?), priority, id LIMIT 1) RETURNING id""",
        (getpid(), time(), lane))
    return isempty(r) ? nothing : Int(r[1].id)
end

"""Jobs marked running by workers that no longer exist go back to pending."""
function release_dead_jobs!(tg)
    for r in _rows(tg, "SELECT id, worker FROM job WHERE status='running'")
        pid_alive(Int(r.worker)) || DBInterface.execute(tg, "UPDATE job SET status='pending', worker=NULL WHERE id=?", (r.id,))
    end
end

"""
    run_export_job(dir, jid; stop, io) -> (scanned, walls, found, inserted)

Scan the source chambers of the job; for each N wall on a face listed in the plan, compute the wall
and insert the chambers of the target types (with their weights and labelled versions) into the
target shards. Partial volume sums are committed with the chambers, so a job interrupted and run
again counts every chamber once.
"""
function run_export_job(dir::AbstractString, jid::Int; stop::Function=() -> false, io::IO=stdout, flush_every::Int=200)
    tg = open_typegraph(dir)
    job = only(_rows(tg, "SELECT * FROM job WHERE id=?", (jid,)))
    plan = Dict{Int,Set{Int}}()
    for part in split(String(job.plan), ';'; keepempty=false)
        e, ts = split(part, ':')
        plan[parse(Int, e)] = Set(parse.(Int, split(ts, ',')))
    end
    targets = sort(collect(union(values(plan)...)))
    shardof = Dict(Int(r.type) => Int(r.shard) for r in _rows(tg, "SELECT type, shard FROM target WHERE type IN ($(join(targets, ",")))"))
    # a target handed over to another machine meanwhile has no target row any more
    gone = setdiff(targets, keys(shardof))
    if !isempty(gone)
        foreach(ts -> setdiff!(ts, gone), values(plan))
        filter!(kv -> !isempty(kv[2]), plan)
        targets = setdiff(targets, gone)
        if isempty(targets)
            close(tg)
            return (scanned=0, walls=0, found=0, inserted=0, anomalies=0, complete=true, seconds=0.0)
        end
    end
    ty = Dict(Int(r.id) => r for r in _rows(tg, "SELECT id, g, hdigest, edges, autE FROM type WHERE id IN ($(join(vcat(targets, [job.source_type]), ",")))"))
    close(tg)
    want = Dict(bytes_digest(ty[t].hdigest) => t for t in targets)
    A = ty[Int(job.source_type)]
    g = Int(A.g); d = g ÷ 2 + 1; nH = 2g - 2; L = lcm_upto(d)
    wrec = WallRecorder(dir, d, Int(job.source_type))
    refedges = parse_edges(String(A.edges))
    cref = canonize(multigraph(nH, refedges))
    cat = open_catalog(dir)
    files = Dict(Int(r.id) => String(r.file) for r in _rows(cat, "SELECT id, file FROM shard WHERE id IN ($(join(vcat(collect(values(shardof)), [job.source]), ",")))"))
    close(cat)
    E = EngineA(g)
    # target databases, opened lazily
    tdb = Dict{Int,Any}()
    function target_db(t)
        get!(tdb, t) do
            db = open_db(joinpath(dir, files[shardof[t]]), vcat(SHARD_SCHEMA, DERIVED_SCHEMA))
            (db=db,
             ins=SQLite.Stmt(db, """INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour, state)
                 VALUES (?,?,?,?,?,?,?,?,?,?,3) ON CONFLICT(digest) DO NOTHING RETURNING id"""),
             nc=SQLite.Stmt(db, "INSERT OR REPLACE INTO nc(id, n) VALUES (?, ?)"),
             nw=SQLite.Stmt(db, "INSERT OR REPLACE INTO nwall(id, n) VALUES (?, ?)"),
             has=SQLite.Stmt(db, "SELECT 1 FROM node WHERE digest=?"),
             anom=SQLite.Stmt(db, "INSERT INTO anomaly(node, text) VALUES (?, ?)"))
        end
    end
    buf = Dict(t => Any[] for t in targets)
    anoms = Dict(t => String[] for t in targets)
    seen = Dict(t => Set{UInt128}() for t in targets)
    scanned = walls = found = inserted = nanom = 0
    function flush_target!(t)
        isempty(buf[t]) && isempty(anoms[t]) && return
        T = target_db(t)
        k = 0
        s = setprecision(() -> BigFloat(0), BigFloat, VOLUME_PRECISION)
        with_transaction(T.db) do
            for (row, n, w, nb) in buf[t]
                for x in DBInterface.execute(T.ins, row)
                    DBInterface.execute(T.nc, (Int(x[1]), n))
                    DBInterface.execute(T.nw, (Int(x[1]), nb))
                    s = setprecision(() -> s + w, BigFloat, VOLUME_PRECISION)
                    k += 1
                end
            end
            for a in anoms[t]
                DBInterface.execute(T.anom, (0, a))
            end
            old = _rows(T.db, "SELECT n, v FROM vsum WHERE job=?", (jid,))
            if isempty(old)
                DBInterface.execute(T.db, "INSERT INTO vsum(job, n, v) VALUES (?,?,?)", (jid, k, string(s)))
            else
                v = setprecision(() -> parse(BigFloat, String(old[1].v)) + s, BigFloat, VOLUME_PRECISION)
                DBInterface.execute(T.db, "UPDATE vsum SET n=?, v=? WHERE job=?", (Int(old[1].n) + k, string(v), jid))
            end
        end
        inserted += k
        empty!(buf[t]); empty!(anoms[t])
    end
    if !isfile(joinpath(dir, files[Int(job.source)]))
        # a complete source whose live file was deleted, after archiving, once this job was planned: the targets
        # are completed by other sources and the finishers
        foreach(T -> close(T.db), values(tdb))
        return (scanned=0, walls=0, found=0, inserted=0, anomalies=0, complete=true, seconds=0.0)
    end
    src = SQLite.DB("file:$(joinpath(dir, files[Int(job.source)]))?mode=ro")
    SQLite.busy_timeout(src, 60_000)
    check_source_digest_version(src, files[Int(job.source)])
    srcrows = [(r[1], r[2]) for r in DBInterface.execute(src, "SELECT datum, digest FROM node WHERE inH=1 AND id BETWEEN ? AND ?", (job.id_from, job.id_to))]
    close(src)
    t0 = time()
    for (datum, digb) in srcrows
        M = decode(datum); dg = bytes_digest(digb); G = analyze_graph(M)
        n1, e1 = H_edge_list(G)
        c1 = canonize(multigraph(n1, e1))
        c1.digest == cref.digest || error("source chamber of the wrong type in job $jid")
        ψ = isomorphism_from(c1, cref)
        R = row_numerators(G, M.ne, L)
        for i in axes(R, 1)
            nz = 0; col = 0
            for j in axes(R, 2)
                R[i, j] != 0 && (nz += 1; col = j)
            end
            nz == 1 || continue
            e = ψ[n1+i] - nH
            haskey(plan, e) || continue
            res = deform_edge(E, M, col, dg; want_digest=ch -> haskey(want, H_digest(ch.Gp)))
            res.status == :ok || continue
            walls += 1
            record_wall!(wrec, res, e)
            res.balanced || push!(anoms[first(plan[e])], "unbalanced wall from source shard $(job.source): $(res.balance_detail)")
            for ch in res.uniq
                ch.digest == 0 && continue
                t = want[H_digest(ch.Gp)]
                found += 1
                ch.digest in seen[t] && continue
                push!(seen[t], ch.digest)
                T = target_db(t)
                isempty(_rows(T.db, "SELECT 1 AS x FROM node WHERE digest=?", (digest_bytes(ch.digest),))) || continue
                Mn = dtm_to_gluing(ch.Tp, ch.Gp, d)
                row, info = node_row(Mn, g, ch.digest, 0; inH=1)
                viol = fd_property_violations(Mn, info)
                isempty(viol) || (push!(anoms[t], "FD property violations $viol"); nanom += 1)
                autE = Int(ty[t].autE)
                n = autE == 1 ? 1 : autE ÷ aut_edge_order(Mn, info.G)
                push!(buf[t], (row, n, chamber_weight(info, n; L), boundary_wall_count(info)))
            end
        end
        scanned += 1
        if scanned % flush_every == 0
            foreach(flush_target!, targets)
            maybe_gc!()
            wait_while_paused(dir)
            stop() && break
        end
    end
    foreach(flush_target!, targets)
    for T in values(tdb)
        close(T.db)
    end
    flush_walls!(wrec)
    return (scanned=scanned, walls=walls, found=found, inserted=inserted, anomalies=nanom, complete=scanned == length(srcrows),
        seconds=time() - t0)
end

"""
True if the prepared query returns a row. The query is reset at once: a statement left open keeps a read
snapshot, and once another process has written to the database a later write transaction on the same
connection fails at once with "database is locked" (seen in a radial finisher while a transfer job wrote
into the same shard).
"""
function _exists(stmt, params)
    q = DBInterface.execute(stmt, params)
    e = !isempty(q)
    DBInterface.close!(q)
    return e
end

# ------------------------------------------------------------------------------------------------
# finishing a stalled target

"""
    finish_target!(dir, shard_id; seed=1, batch=16, entries=16, autE=nothing, shared_cache=true, stop, io,
                   progress_every=60.0) -> NamedTuple

Finish a transfer target whose volume stalled below Cat_{g/2} by exploring outward from its gap. The
chambers this exploration finds are explored first; the transferred chambers (state 3) enter the frontier
`entries` at a time, in a random order (`seed`), only when the frontier is empty: in an experiment with type
17396 the missing chambers formed a few large pieces joined by T walls, so a handful of entries and a
sweep through the missing chambers recover almost all of them. Every new chamber is
stored with its labelled versions (nc), its walls on boundary faces (nwall) and its weight (the vsum row
of job id -1), and the exploration stops as soon as the volume reaches Cat_{g/2}: the type is then
complete (the next certify_targets! certifies it). Returns (status, explored_new, explored_entries, found,
walls, volume, seconds) with status :complete, :exhausted (every transferred chamber explored and the
volume still short: the gap is not joined to them by T walls; seed with a fibre), :error (volume above
Cat) or :stopped. Restartable: the states, the vsum row and the stored chambers are the progress.
"""
function finish_target!(dir::AbstractString, shard_id::Int; seed::Int=1, batch::Int=16, entries::Int=16,
        autE::Union{Nothing,Int}=nothing, shared_cache::Bool=true, stop::Function=() -> should_stop(dir),
        io::IO=stdout, progress_every::Float64=60.0, seeds=())
    cat = open_catalog(dir)
    s = only(_rows(cat, "SELECT d, file, hdigest FROM shard WHERE id=?", (shard_id,)))
    close(cat)
    d = Int(s.d); g = 2d - 2; L = lcm_upto(d); C = catalan(g ÷ 2); hd = bytes_digest(s.hdigest)
    if autE === nothing
        tg = open_typegraph(dir)
        autE = Int(only(_rows(tg, "SELECT autE FROM type WHERE hdigest=?", (s.hdigest,))).autE)
        close(tg)
    end
    db = open_db(joinpath(dir, s.file), vcat(SHARD_SCHEMA, DERIVED_SCHEMA))
    E = EngineA(g)
    cache = shared_cache ? shared_wall_cache(shard_id) : WallCache(22)
    me = getpid()
    tg = open_typegraph(dir)
    wrec = WallRecorder(dir, d, Int(only(_rows(tg, "SELECT id FROM type WHERE hdigest=?", (s.hdigest,))).id))
    close(tg)
    V, _ = shard_volume(db)
    old = _rows(db, "SELECT n, v FROM vsum WHERE job=-1")
    fn = isempty(old) ? 0 : Int(old[1].n)
    fv = setprecision(() -> isempty(old) ? BigFloat(0) : parse(BigFloat, String(old[1].v)), BigFloat, VOLUME_PRECISION)
    pool = Random.shuffle(Random.Xoshiro(seed), [Int(r.id) for r in _rows(db, "SELECT id FROM node WHERE state=3")])
    claim = SQLite.Stmt(db, """UPDATE node SET state=1, worker=? WHERE id IN
        (SELECT id FROM node WHERE state=0 AND state < 2 ORDER BY id LIMIT ?) RETURNING id, digest, datum, depth""")
    has = SQLite.Stmt(db, "SELECT 1 FROM node WHERE digest=?")
    ins = SQLite.Stmt(db, """INSERT INTO node(digest, datum, mult, D, lT, tripods, cycdil, depth, inH, detour)
        VALUES (?,?,?,?,?,?,?,?,?,?) ON CONFLICT(digest) DO NOTHING RETURNING id""")
    done = SQLite.Stmt(db, "UPDATE node SET state=2 WHERE id=?")
    promote = SQLite.Stmt(db, "UPDATE node SET state=0 WHERE id=? AND state=3")
    ncs = SQLite.Stmt(db, "INSERT OR REPLACE INTO nc(id, n) VALUES (?, ?)")
    nws = SQLite.Stmt(db, "INSERT OR REPLACE INTO nwall(id, n) VALUES (?, ?)")
    anom = SQLite.Stmt(db, "INSERT INTO anomaly(node, text) VALUES (?, ?)")
    with_transaction(() -> release_dead_claims!(db), db)
    pos = 0; nent = 0; nexp = 0; found = 0; walls = 0
    seen = Set{UInt128}()
    t0 = time(); tlast = t0
    status = :exhausted
    # seeds (e.g. the points of a fibre, for a type without chambers): stored with their weights, as frontier
    if !isempty(seeds)
        bs = setprecision(() -> BigFloat(0), BigFloat, VOLUME_PRECISION); k = 0
        with_transaction(db) do
            for (M, dg) in seeds
                _exists(has, (digest_bytes(dg),)) && continue
                row, info = node_row(M, g, dg, 0)
                n = autE == 1 ? 1 : autE ÷ aut_edge_order(M, info.G)
                w = chamber_weight(info, n; L)
                for x in DBInterface.execute(ins, row)
                    DBInterface.execute(ncs, (Int(x[1]), n)); DBInterface.execute(nws, (Int(x[1]), boundary_wall_count(info)))
                    bs = setprecision(() -> bs + w, BigFloat, VOLUME_PRECISION); k += 1
                end
            end
            fn += k; fv = setprecision(() -> fv + bs, BigFloat, VOLUME_PRECISION)
            DBInterface.execute(db, "INSERT OR REPLACE INTO vsum(job, n, v) VALUES (-1, ?, ?)", (fn, string(fv)))
        end
        V = setprecision(() -> V + bs, BigFloat, VOLUME_PRECISION); found += k
    end
    println(io, "$(_stamp()) finisher $me on shard $shard_id: volume $(Float64(V / C * 100)) % with $(length(pool)) transferred chambers as entries",
        isempty(seeds) ? "" : " and $(length(seeds)) seed(s)")
    flush(io)
    while true
        maybe_gc!()
        wait_while_paused(dir)
        stop() && (status = :stopped; break)
        claimed = with_transaction(db) do
            [(Int(r[1]), bytes_digest(r[2]), decode(r[3]), Int(r[4])) for r in DBInterface.execute(claim, (me, batch))]
        end
        if isempty(claimed)
            # transfer jobs may have added chambers meanwhile: the volume in the database is the reference
            V, _ = shard_volume(db)
            abs(V - C) < VOLUME_TOLERANCE && (status = :complete; break)
            V > C && (status = :error; break)
            pos >= length(pool) && break                          # every transferred chamber explored
            k = min(length(pool), pos + entries)
            with_transaction(db) do
                foreach(i -> DBInterface.execute(promote, (pool[i],)), (pos + 1):k)
            end
            nent += k - pos; pos = k
            continue
        end
        newrows = Any[]; anomalies = Tuple{Int,String}[]
        for (id, dg, M, depth) in claimed
            for t1 in 1:M.ne
                res = deform_edge(E, M, t1, dg; seen_walls=cache, want_digest=ch -> H_digest(ch.Gp) == hd)
                res.status == :ok || continue
                walls += 1
                record_wall!(wrec, res, t1)
                for a in res.anomalies
                    push!(anomalies, (id, "edge $t1: $a"))
                end
                for ch in res.chambers
                    (ch.digest == 0 || ch.digest in seen) && continue
                    push!(seen, ch.digest)
                    _exists(has, (digest_bytes(ch.digest),)) && continue
                    Mn = dtm_to_gluing(ch.Tp, ch.Gp, d)
                    row, info = node_row(Mn, g, ch.digest, depth + 1)
                    viol = fd_property_violations(Mn, info)
                    isempty(viol) || push!(anomalies, (id, "FD property violations $viol in new node"))
                    n = autE == 1 ? 1 : autE ÷ aut_edge_order(Mn, info.G)
                    push!(newrows, (row, n, chamber_weight(info, n; L), boundary_wall_count(info)))
                end
            end
        end
        bs = setprecision(() -> BigFloat(0), BigFloat, VOLUME_PRECISION); k = 0
        with_transaction(db) do
            for (row, n, w, nb) in newrows
                for x in DBInterface.execute(ins, row)
                    DBInterface.execute(ncs, (Int(x[1]), n)); DBInterface.execute(nws, (Int(x[1]), nb))
                    bs = setprecision(() -> bs + w, BigFloat, VOLUME_PRECISION); k += 1
                end
            end
            foreach(c -> DBInterface.execute(done, (c[1],)), claimed)
            foreach(a -> DBInterface.execute(anom, a), anomalies)
            fn += k; fv = setprecision(() -> fv + bs, BigFloat, VOLUME_PRECISION)
            DBInterface.execute(db, "INSERT OR REPLACE INTO vsum(job, n, v) VALUES (-1, ?, ?)", (fn, string(fv)))
        end
        found += k; nexp += length(claimed)
        V = setprecision(() -> V + bs, BigFloat, VOLUME_PRECISION)
        length(seen) > 5_000_000 && empty!(seen)
        if abs(V - C) < VOLUME_TOLERANCE
            status = :complete; break
        elseif V > C
            status = :error; break
        end
        if time() - tlast > progress_every
            tlast = time()
            V, _ = shard_volume(db)                               # includes chambers added by transfer meanwhile
            abs(V - C) < VOLUME_TOLERANCE && (status = :complete; break)
            V > C && (status = :error; break)
            println(io, "$(_stamp()) explored $(nexp - nent) found + $nent entries, $found new chambers, $walls walls, ",
                "volume $(round(Float64(V / C * 100), digits=5)) %, $(round((nexp) / (tlast - t0), digits=1)) explored/s")
            flush(io)
        end
    end
    close(db)
    flush_walls!(wrec)
    r = (status=status, explored_new=nexp - nent, explored_entries=nent, found=found, walls=walls,
         volume=Float64(V / C), seconds=time() - t0)
    println(io, "$(_stamp()) finisher on shard $shard_id: $(r.status) — explored $(r.explored_new) found chambers and ",
        "$(r.explored_entries) entries, $(r.found) new chambers, volume $(round(100r.volume, digits=6)) %, $(round(r.seconds / 60, digits=1)) min")
    flush(io)
    return r
end

"""
    claim_finish!(dir; d=5, worker=getpid()) -> (type, shard, volume) or nothing

The stalled transfer target closest to completion, for a finisher: a P2/P3 target ('deriving' or
'partial') without pending or running export jobs, with the largest volume found. Its status (target and
catalogue) becomes 'finishing', which the planners and certify_targets! leave alone.
"""
function claim_finish!(dir::AbstractString; d::Int=5, worker::Integer=getpid(), slot::Int=0)
    tg = open_typegraph(dir)
    busy = Set(Int(r.type) for r in _rows(tg, """SELECT DISTINCT jt.type AS type FROM job_target jt JOIN job j
        ON j.id = jt.job WHERE j.status IN ('pending', 'running')"""))
    # TM_FINISH_PENDING_MIN (a fraction, e.g. 0.95; unset = off): a type with pending (not running) export jobs is a
    # candidate too once its volume reaches that share of Cat_{g/2} (for finishers that would idle while the
    # transfers are paused; concurrent inserts are safe, end_finish! certifies at once, and certify_targets! then
    # drops the complete type from the pending jobs)
    pmin = tryparse(Float64, get(ENV, "TM_FINISH_PENDING_MIN", ""))
    running = pmin === nothing ? busy : Set(Int(r.type) for r in _rows(tg, """SELECT DISTINCT jt.type AS type FROM
        job_target jt JOIN job j ON j.id = jt.job WHERE j.status = 'running'"""))
    cat = open_catalog(dir)
    # tie-break: the number of complete neighbour types (leverage; the volume found already measures it per chamber)
    adj = type_neighbours(tg)
    complete = Set(t for (t, s) in catalog_types(dir, tg, d) if s.status == "complete")
    known(t) = count(in(complete), adj[t])
    cand = Tuple{Float64,Int,Int,Int}[]
    oversize = Set{Int}()                          # candidates over the slot's maximum (finish_max_gb_soft)
    remote = remote_claimed(tg)
    # DIR/control/finish_min_gb: only shards larger than that many GB; no file = any size
    mingb = let mf = joinpath(dir, "control", "finish_min_gb")
        isfile(mf) ? something(tryparse(Float64, strip(read(mf, String))), 0.0) : 0.0
    end
    # DIR/control/finish_min_gb_<slot>: that slot's own minimum, in place of finish_min_gb
    mingb = let mf = joinpath(dir, "control", "finish_min_gb_$(slot)")
        slot > 0 && isfile(mf) ? something(tryparse(Float64, strip(read(mf, String))), mingb) : mingb
    end
    # DIR/control/finish_max_gb: only shards up to that many GB; no file = any size
    maxgb = let mf = joinpath(dir, "control", "finish_max_gb")
        isfile(mf) ? something(tryparse(Float64, strip(read(mf, String))), 0.0) : 0.0
    end
    # DIR/control/finish_max_gb_<slot>: that slot's own maximum, in place of finish_max_gb
    maxgb = let mf = joinpath(dir, "control", "finish_max_gb_$(slot)")
        slot > 0 && isfile(mf) ? something(tryparse(Float64, strip(read(mf, String))), maxgb) : maxgb
    end
    # DIR/control/finish_ssd_only: present = shards behind a symlink (moved to an external disk) are skipped
    ssd_only = isfile(joinpath(dir, "control", "finish_ssd_only"))
    # DIR/control/finish_max_gb_soft: present = the maximum is
    # a preference, a shard over it is taken only when no shard within it is a candidate
    soft = maxgb > 0 && isfile(joinpath(dir, "control", "finish_max_gb_soft"))
    for t in _rows(tg, "SELECT type, shard FROM target WHERE policy IN ('P2', 'P3') AND status IN ('deriving', 'partial')")
        (Int(t.type) in running || Int(t.type) in remote) && continue
        f = joinpath(dir, only(_rows(cat, "SELECT file FROM shard WHERE id=?", (t.shard,))).file)
        mingb > 0 && isfile(f) && filesize(f) <= mingb * 1e9 && continue
        over = maxgb > 0 && isfile(f) && filesize(f) > maxgb * 1e9
        over && !soft && continue
        # a shard behind a symlink (moved to an external disk) is finished there in place; only a link whose drive
        # is missing is skipped
        islink(f) && !isfile(f) && continue
        ssd_only && islink(f) && continue
        db = SQLite.DB("file:$(f)?mode=ro")
        SQLite.busy_timeout(db, 60_000)
        v = setprecision(BigFloat, VOLUME_PRECISION) do
            sum((parse(BigFloat, String(r[1])) for r in DBInterface.execute(db, "SELECT v FROM vsum")); init=BigFloat(0))
        end
        close(db)
        # already at the full volume: waiting for the certification pass, nothing to finish
        abs(v - catalan(d - 1)) < VOLUME_TOLERANCE && continue
        # a type with pending jobs only above TM_FINISH_PENDING_MIN of its volume
        Int(t.type) in busy && (pmin === nothing || v < pmin * catalan(d - 1)) && continue
        v > 0 && push!(cand, (Float64(v), known(Int(t.type)), Int(t.type), Int(t.shard)))
        v > 0 && over && push!(oversize, Int(t.type))
    end
    sort!(cand; rev=true)
    # shards within the maximum first; with finish_max_gb_soft the others follow
    sort!(cand; by=c -> c[3] in oversize)
    C = catalan(d - 1)
    for (v, _, t, s) in cand
        isempty(_rows(tg, "UPDATE target SET status='finishing', worker=? WHERE type=? AND status IN ('deriving', 'partial') RETURNING type",
            (Int(worker), t))) && continue
        DBInterface.execute(cat, "UPDATE shard SET status='finishing' WHERE id=?", (s,))
        close(cat); close(tg)
        return (type=t, shard=s, volume=Float64(v / C))
    end
    close(cat); close(tg)
    return nothing
end

"""
    end_finish!(dir, type, shard, status)

After finish_target!: :complete → 'deriving' (the next certify_targets! certifies it by volume);
:stopped → 'partial' (resumable); :exhausted → 'stuck' (the gap is not joined to the transferred chambers
by T walls: needs a fibre seed; left for inspection); :error → 'error' (volume above Cat: an anomaly).
"""
function end_finish!(dir::AbstractString, t::Int, shard::Int, status::Symbol; io::IO=stdout)
    if status == :complete
        # certify at once: left 'deriving' for the next pass, a type could be claimed again meanwhile
        # (seen in a test: one type claimed 86 times in two minutes)
        tg = open_typegraph(dir); cat = open_catalog(dir)
        file = only(_rows(cat, "SELECT file, g FROM shard WHERE id=?", (shard,)))
        db = open_db(joinpath(dir, file.file), vcat(SHARD_SCHEMA, DERIVED_SCHEMA))
        V, _ = shard_volume(db)
        ok = abs(V - catalan(Int(file.g) ÷ 2)) < VOLUME_TOLERANCE
        ok && _certify!(tg, cat, db, t, shard, String(only(_rows(tg, "SELECT policy FROM target WHERE type=?", (t,))).policy), V; io)
        close(db); close(cat); close(tg)
        ok && return "complete"
    end
    st = status == :complete ? "deriving" : status == :stopped ? "partial" : status == :exhausted ? "stuck" : "error"
    tg = open_typegraph(dir)
    DBInterface.execute(tg, "UPDATE target SET status=?, worker=NULL WHERE type=?", (st, t))
    close(tg)
    cat = open_catalog(dir)
    DBInterface.execute(cat, "UPDATE shard SET status=? WHERE id=?", (st, shard))
    close(cat)
    return st
end

"""Targets left 'finishing' by finishers that no longer exist go back to 'partial' (their progress is kept)."""
function release_dead_finishers!(dir::AbstractString)
    tg = open_typegraph(dir)
    dead = [(Int(r.type), Int(r.shard)) for r in _rows(tg, "SELECT type, shard, worker FROM target WHERE status='finishing'")
            if r.worker === missing || !pid_alive(Int(r.worker))]
    close(tg)
    foreach(x -> end_finish!(dir, x[1], x[2], :stopped), dead)
    return length(dead)
end

"""
    stop_helpers!(dir, t; wait=300, io=stdout) -> Int

Asks the helpers on type `t` (further finishers on the same shard, registered as DIR/control/helpers/<t>_<pid>) to
stop, through DIR/control/stop_<pid>, and waits for them up to `wait` seconds. A finisher calls this before it hands
its type back, so that no helper still writes to the shard once the type is certified or released. Returns the
number of helpers asked.
"""
function stop_helpers!(dir::AbstractString, t::Integer; wait::Real=300, io::IO=stdout)
    d = joinpath(dir, "control", "helpers")
    isdir(d) || return 0
    helper(p) = try occursin("finish_helper", read("/proc/$p/cmdline", String)) catch; false end
    pids = Int[]
    for f in readdir(d)
        m = match(r"^(\d+)_(\d+)$", f)
        (m === nothing || parse(Int, m[1]) != t) && continue
        p = parse(Int, m[2])
        helper(p) ? push!(pids, p) : rm(joinpath(d, f); force=true)
    end
    isempty(pids) && return 0
    foreach(p -> touch(joinpath(dir, "control", "stop_$p")), pids)
    t0 = time()
    while any(helper, pids) && time() - t0 < wait
        sleep(2)
    end
    left = filter(helper, pids)
    foreach(p -> p in left || rm(joinpath(dir, "control", "stop_$p"); force=true), pids)
    println(io, Libc.strftime("%H:%M:%S", time()), " type $t: stopped $(length(pids) - length(left)) helper(s)",
        isempty(left) ? "" : "; $(length(left)) still running after $(wait) s")
    flush(io)
    return length(pids)
end

"""
Lane 0 (one-shot exports of complete types): the export with the fewest jobs left goes first, so that
its targets are certified, and become sources, as early as possible (in the order of planning, small sources
would wait behind large ones). The kind (priority % 100) is kept.
"""
function reprioritize_exports!(tg; low_volume::Bool=false)
    # low_volume (the supervisor passes it while DIR/control/priority_low_volume exists): the lowest volume among a job's
    # targets, in 5 % buckets from the table target_volume (filled by a separate program, not included here), comes
    # before the jobs left in its export. A job with no target in the table (all complete, or not yet measured) goes
    # last, as bucket 20.
    DBInterface.execute(tg, "CREATE TABLE IF NOT EXISTS target_volume(type INTEGER PRIMARY KEY, v REAL, t REAL)")
    DBInterface.execute(tg, """UPDATE job SET priority = priority % 100 + 100 * (
        ? * 100000 * coalesce((SELECT min(CAST(tv.v * 20 AS INTEGER)) FROM job_target jt JOIN target_volume tv
            ON tv.type = jt.type WHERE jt.job = job.id), 20) +
        min(99999, (SELECT count(*) FROM job j2
            WHERE j2.source = job.source AND j2.plan = job.plan AND j2.status IN ('pending', 'running'))))
        WHERE status = 'pending' AND coalesce(lane, 0) = 0""", (low_volume ? 1 : 0,))
end

# ------------------------------------------------------------------------------------------------
# radial growth from the caterpillar of loops

"""The id of the caterpillar of loops (where the constructive flip paths start) in the type graph."""
function caterpillar_type(tg; g::Int=8)
    nH, edges = caterpillar_H(g)
    hd = canonize(multigraph(nH, edges)).digest
    return Int(only(_rows(tg, "SELECT id FROM type WHERE hdigest=?", (digest_bytes(hd),))).id)
end

"""Distance (number of flips across faces) of every type from the caterpillar of loops."""
function caterpillar_distances(tg; g::Int=8)
    adj = type_neighbours(tg)
    c = caterpillar_type(tg; g)
    dist = fill(typemax(Int), length(adj)); dist[c] = 0
    q = [c]; i = 1
    while i <= length(q)
        x = q[i]; i += 1
        for y in adj[x]
            dist[y] == typemax(Int) || continue
            dist[y] = dist[x] + 1; push!(q, y)
        end
    end
    return dist
end

"""
    claim_radial!(dir; d=5, worker=getpid(), dist=nothing) -> (type, shard, dist, known) or nothing

Radial growth from the caterpillar of loops: the incomplete type nearest to it, ties broken by the number of
complete neighbour types (leverage), that is not explored and not being finished (pending export jobs do
not matter). A type without a shard gets one (target policy 'R'). Its status becomes 'finishing'.
"""
function claim_radial!(dir::AbstractString; d::Int=5, worker::Integer=getpid(), dist=nothing)
    tg = open_typegraph(dir)
    dist === nothing && (dist = caterpillar_distances(tg; g=2d - 2))
    adj = type_neighbours(tg)
    sh = catalog_types(dir, tg, d)
    targets = Dict(Int(r.type) => String(r.status) for r in _rows(tg, "SELECT type, status FROM target"))
    complete = Set(t for (t, s) in sh if s.status == "complete")
    remote = remote_claimed(tg)
    cand = Tuple{Int,Int,Int}[]
    for t in eachindex(adj)
        t in remote && continue                                    # another machine builds it
        if haskey(sh, t)
            sh[t].status == "complete" && continue
            get(targets, t, "") in ("deriving", "partial") || continue     # explored, finishing, stuck or error
            # a shard moved to an external disk is worked on in place; a link whose drive is missing is skipped
            (p = joinpath(dir, sh[t].file); islink(p) && !isfile(p)) && continue
        end
        # pending export jobs do not hold the radial front back: near the caterpillar a fibre and a short
        # exploration finish a type in seconds, and concurrent inserts are safe (each chamber counted once)
        push!(cand, (dist[t], -count(in(complete), adj[t]), t))
    end
    sort!(cand)
    for (dt, mk, t) in cand
        sid = with_transaction(() -> ensure_target!(dir, tg, t, "R", 0, d), tg)
        isempty(_rows(tg, "UPDATE target SET status='finishing', worker=? WHERE type=? AND status IN ('deriving', 'partial') RETURNING type",
            (Int(worker), t))) && continue
        cat = open_catalog(dir)
        DBInterface.execute(cat, "UPDATE shard SET status='finishing' WHERE id=?", (sid,))
        close(cat); close(tg)
        return (type=t, shard=sid, dist=dt, known=-mk)
    end
    close(tg)
    return nothing
end

# ------------------------------------------------------------------------------------------------
# transfer on a second machine: one type at a time, from the complete shards on its disk

"""
    transfer_into!(dir, t; d=5, chunk=40_000, stop, io) -> (status, sources, jobs, inserted, seconds)

Transfer into type `t` from every complete neighbour type whose shard is on this machine's disk (a second
machine builds whole types): for each such source, export jobs (local
table job, one per chunk of the source's node ids) whose plan is every edge of the source with a flip
leading to `t`, run here one after another. A source across a face that is a bridge of `t` (P1) gives all
of `t` and goes first; the transfer ends as soon as the volume is Cat_{g/2}. The target shard must exist
(ensure_target!). Restartable: a job done is not run again, and a job interrupted and run again counts
every chamber once (its vsum row). Status :done or :stopped. `runner`: a function of the job id run instead of
`run_export_job` (e.g. `jid -> run_export_job_rust(bin, dir, jid)`); it obeys the stop files itself.
"""
function transfer_into!(dir::AbstractString, t::Int; d::Int=5, chunk::Int=40_000, stop::Function=() -> should_stop(dir),
        io::IO=stdout, runner=nothing)
    t0 = time()
    tg = open_typegraph(dir)
    sh = catalog_types(dir, tg, d)
    haskey(sh, t) || error("type $t has no shard: ensure_target! first")
    edges = Dict{Int,Set{Int}}(); p1 = Set{Int}()
    for r in _rows(tg, "SELECT type, edge, partner_bridge FROM face WHERE partner=? AND type != ?", (t, t))
        A = Int(r.type)
        s = get(sh, A, nothing)
        (s === nothing || s.status != "complete" || !isfile(joinpath(dir, s.file))) && continue
        push!(get!(edges, A, Set{Int}()), Int(r.edge))
        r.partner_bridge == 1 && push!(p1, A)
    end
    srcs = sort(collect(keys(edges)); by=A -> (!(A in p1), A))
    C = catalan(d - 1)
    tfile = joinpath(dir, sh[t].file)
    volume() = (db = SQLite.DB(tfile); SQLite.busy_timeout(db, 60_000); V = first(shard_volume(db)); close(db); V)
    njobs = 0; inserted = 0; status = :done
    for A in srcs
        abs(volume() - C) < VOLUME_TOLERANCE && break
        s = sh[A]
        jobs = _rows(tg, """SELECT j.id, j.status FROM job j JOIN job_target jt ON jt.job = j.id
                            WHERE jt.type=? AND j.source=? ORDER BY j.id""", (t, s.shard))
        if isempty(jobs)
            src = SQLite.DB("file:$(joinpath(dir, s.file))?mode=ro")
            n = coalesce(only(_rows(src, "SELECT max(id) AS n FROM node")).n, 0)
            close(src)
            ptxt = join(["$e:$t" for e in sort(collect(edges[A]))], ";")
            with_transaction(tg) do
                for a in 1:chunk:n
                    DBInterface.execute(tg, """INSERT INTO job(source, source_type, plan, id_from, id_to, priority, status, created)
                        VALUES (?,?,?,?,?,?,?,?)""", (s.shard, A, ptxt, a, min(n, a + chunk - 1), A in p1 ? 0 : 1, "pending", time()))
                    DBInterface.execute(tg, "INSERT INTO job_target(job, type) VALUES (?,?)", (SQLite.last_insert_rowid(tg), t))
                end
            end
            jobs = _rows(tg, """SELECT j.id, j.status FROM job j JOIN job_target jt ON jt.job = j.id
                                WHERE jt.type=? AND j.source=? ORDER BY j.id""", (t, s.shard))
        end
        println(io, "$(_stamp()) transfer into type $t from shard $(s.shard) (type $A$(A in p1 ? ", P1: a bridge of the target" : ""), ",
            "edges $(join(sort(collect(edges[A])), ","))): $(count(j -> j.status != "done", jobs)) of $(length(jobs)) jobs to run")
        flush(io)
        for j in jobs
            j.status == "done" && continue
            DBInterface.execute(tg, "UPDATE job SET status='running', worker=?, started=? WHERE id=?", (getpid(), time(), j.id))
            c0 = time()
            r = runner === nothing ? run_export_job(dir, Int(j.id); stop, io) : runner(Int(j.id))
            DBInterface.execute(tg, """UPDATE job SET status=?, worker=NULL, finished=?, scanned=?, walls=?, found=?, inserted=?, cpu=?,
                anomalies=? WHERE id=?""", (r.complete ? "done" : "pending", time(), r.scanned, r.walls, r.found, r.inserted,
                time() - c0, r.anomalies, j.id))
            inserted += r.inserted; njobs += 1
            r.complete || (status = :stopped; break)
        end
        status == :stopped && break
        V = volume()
        println(io, "$(_stamp()) transfer from shard $(s.shard) done: volume $(round(Float64(V / C * 100), digits=5)) %, ",
            "$inserted chambers inserted so far")
        flush(io)
    end
    close(tg)
    return (status=status, sources=length(srcs), jobs=njobs, inserted=inserted, seconds=time() - t0)
end

# ------------------------------------------------------------------------------------------------
# the Rust worker (rust/tm, tm-worker): the same work on the same tables, run as a child process

"""Run `cmd`, copying its output to `io` except its `RESULT` line, which is returned (split into words)."""
function _run_result(cmd::Cmd, io::IO, what::AbstractString)
    res = ""
    p = open(cmd, "r")
    for line in eachline(p)
        if startswith(line, "RESULT ")
            res = line
        else
            println(io, line); flush(io)
        end
    end
    wait(p)
    (success(p) && !isempty(res)) || error("tm-worker failed on $what (exit code $(p.exitcode))")
    return split(res)[2:end]
end

"""
    run_export_job_rust(bin, dir, jid; io) -> NamedTuple

`run_export_job` in the Rust worker `bin` (`tm-worker run-job`): the same tables and the same result; the job row
is left to the caller. Obeys this process's stop and pause files.
"""
function run_export_job_rust(bin::AbstractString, dir::AbstractString, jid::Int; io::IO=stdout)
    x = _run_result(`$bin run-job --dir $dir --job $jid --control-pid $(getpid())`, io, "job $jid")
    return (scanned=parse(Int, x[1]), walls=parse(Int, x[2]), found=parse(Int, x[3]), inserted=parse(Int, x[4]),
            anomalies=parse(Int, x[5]), complete=x[6] == "1", seconds=parse(Float64, x[7]))
end

"""
    finish_target_rust(bin, dir, shard_id; seed=1, seeds=(), max_seconds=0, io) -> NamedTuple

`finish_target!` (private wall cache) in the Rust worker `bin` (`tm-worker finish-shard`), with the same result.
`seeds`: (datum, digest) pairs, as for finish_target!. `max_seconds` > 0: stop (status :stopped) after that
long. Obeys this process's stop and pause files.
"""
function finish_target_rust(bin::AbstractString, dir::AbstractString, shard_id::Int; seed::Int=1, seeds=(),
        max_seconds::Real=0, io::IO=stdout)
    args = ["finish-shard", "--dir", dir, "--shard", string(shard_id), "--seed", string(seed), "--control-pid", string(getpid())]
    max_seconds > 0 && append!(args, ["--max-seconds", string(max_seconds)])
    f = ""
    if !isempty(seeds)
        f = tempname()
        open(io2 -> foreach(s -> println(io2, bytes2hex(encode(s[1]))), seeds), f, "w")
        append!(args, ["--seeds", f])
    end
    x = try
        _run_result(`$bin $args`, io, "shard $shard_id")
    finally
        isempty(f) || rm(f; force=true)
    end
    return (status=Symbol(x[1]), explored_new=parse(Int, x[2]), explored_entries=parse(Int, x[3]), found=parse(Int, x[4]),
            walls=parse(Int, x[5]), volume=parse(Float64, x[6]), seconds=parse(Float64, x[7]))
end

"""Complete neighbour types of `t` whose shard is on this disk and that have no export job into `t` yet: sources
that appeared while `t` was being built (another build completed, or a restore from an archive)."""
function new_transfer_sources(dir::AbstractString, t::Int; d::Int=5)
    tg = open_typegraph(dir)
    sh = catalog_types(dir, tg, d)
    have = Set(Int(r.source) for r in _rows(tg, """SELECT DISTINCT j.source AS source FROM job j JOIN job_target jt
        ON jt.job = j.id WHERE jt.type=?""", (t,)))
    out = Int[]
    for r in _rows(tg, "SELECT DISTINCT type FROM face WHERE partner=? AND type != ?", (t, t))
        s = get(sh, Int(r.type), nothing)
        (s === nothing || s.status != "complete" || s.shard in have || !isfile(joinpath(dir, s.file))) && continue
        push!(out, Int(r.type))
    end
    close(tg)
    return out
end

"""The points (datum, digest) of the full fibre over a random point of C_T, lifted from the caterpillar."""
function fibre_seed_points(dir::AbstractString, t::Int; rng::AbstractRNG=Random.default_rng(), tries::Int=10)
    tg = open_typegraph(dir)
    ty = only(_rows(tg, "SELECT g, hdigest, edges FROM type WHERE id=?", (t,)))
    close(tg)
    g = Int(ty.g); hd = bytes_digest(ty.hdigest)
    E = EngineA(g)
    for _ in 1:tries
        try
            pts, _, _, _ = lift_to_graph(E, 2g - 2, parse_edges(String(ty.edges)), rng)
            fibre_sum(pts) == catalan(g ÷ 2) || error("fibre sum ≠ Cat_$(g ÷ 2) for type $t")
            all(H_digest(p.G) == hd for p in pts) || error("fibre points of another type for type $t")
            return [(p.M, p.digest) for p in pts]
        catch e
            e isa NonGeneric || rethrow()
        end
    end
    error("path lifting failed for type $t")
end
