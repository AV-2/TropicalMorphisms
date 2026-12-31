# Wall census of a whole genus (one question it answers: is there a codimension-1 wall — a limit in
# the sense of Part I — whose multiplicity is the Catalan number Cat_{g/2}, the degree of the map?).
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/wall_census.jl G OUT.sqlite
#
# Enumerates every full-dimensional morphism of genus G (d = G/2 + 1) from the caterpillar seeds, as
# enumerate_fd does, and records every distinct wall with its adjacent chambers. Feasible for G = 4 (144
# chambers) and G = 6 (651,495 chambers, about an hour); not for G = 8.
#
# Multiplicity of a wall (the engine's balancing, wall_balance in engine_a.jl):
#   T wall (all vertices trivalent, H keeps its type): sum of |Mult| over the adjacent chambers of one sign
#          (both signs give the same sum);
#   N wall (one 4-valent vertex: a boundary face, three resolution types): sum of |Mult| over the adjacent
#          chambers of one resolution type (equal for the three) = common |Mult| × chambers per type.
# Shape: "p,q" (chambers of each sign) for T walls, "a,b,c" (chambers per resolution type) for N walls.
#
# OUT tables:
#   chamber(id, digest, datum, hdigest, mult)               every FD morphism
#   wall(id, digest, kind, valw, label, nch, shape, mult, balanced, datum)   datum = the limit morphism M0
#   wall_chamber(wall, chamber, ctype, sign, mult)          adjacency: chamber = chamber id
#   summary(key, value)                                      counts and the histogram, as text
using TropicalMorphisms, SQLite, DBInterface
const TM = TropicalMorphisms

g = parse(Int, ARGS[1]); out = ARGS[2]
isfile(out) && error("$out exists: remove it first")
db = SQLite.DB(out)
for q in ["PRAGMA journal_mode=WAL",
          "CREATE TABLE chamber(id INTEGER PRIMARY KEY, digest BLOB UNIQUE, datum BLOB, hdigest BLOB, mult INTEGER)",
          "CREATE TABLE wall(id INTEGER PRIMARY KEY, digest BLOB UNIQUE, kind TEXT, valw INTEGER, label TEXT, nch INTEGER, shape TEXT, mult INTEGER, balanced INTEGER, datum BLOB)",
          "CREATE TABLE wall_chamber(wall INTEGER, chamber INTEGER, ctype INTEGER, sign INTEGER, mult INTEGER)",
          "CREATE TABLE summary(key TEXT PRIMARY KEY, value TEXT)"]
    DBInterface.execute(db, q)
end

function wall_stats(res)
    k = res.wall.kind
    if k == :N
        tc = [count(c -> c.ctype == j, res.uniq) for j in 1:3]
        m = sum((abs(c.mult) for c in res.uniq if c.ctype == 1); init=Int128(0))
        return "N", Int(m), join(tc, ",")
    elseif k == :T
        p = count(c -> c.sign > 0, res.uniq); q = count(c -> c.sign < 0, res.uniq)
        m = sum((abs(c.mult) for c in res.uniq if c.sign > 0); init=Int128(0))
        return "T", Int(m), "$p,$q"
    end
    return String(k), 0, "?"
end

E = EngineA(g); d = g ÷ 2 + 1
index = Dict{UInt128,Int}(); nodes = Tuple{UInt128,TM.GluingDatum}[]
seen = Set{UInt128}()
hist = Dict{Tuple{String,Int,String},Int}()
pending_ch = Any[]; pending_w = Any[]; pending_wc = Any[]
nwall = 0; unbalanced = 0; anomalies = 0
function add!(M, dg)
    push!(nodes, (dg, M)); index[dg] = length(nodes)
    G = analyze_graph(M); n1, e1 = TM.H_edge_list(G); hd = canonize(TM.multigraph(n1, e1)).digest
    info = TM.fd_analyze(M, g; G=G)
    push!(pending_ch, (length(nodes), TM.digest_bytes(dg), encode(M), TM.digest_bytes(hd), Int(abs(info.mult))))
end
for b in ballot_sequences(g)
    M = caterpillar_seed(g, b); dg = morphism_digest(M, analyze_graph(M))
    haskey(index, dg) || add!(M, dg)
end
function flush!()
    TM.with_transaction(db) do
        foreach(x -> DBInterface.execute(db, "INSERT INTO chamber VALUES (?,?,?,?,?)", x), pending_ch)
        foreach(x -> DBInterface.execute(db, "INSERT INTO wall VALUES (?,?,?,?,?,?,?,?,?,?)", x), pending_w)
        foreach(x -> DBInterface.execute(db, "INSERT INTO wall_chamber VALUES (?,?,?,?,?)", x), pending_wc)
    end
    empty!(pending_ch); empty!(pending_w); empty!(pending_wc)
end
t0 = time(); head = 1
while head <= length(nodes)
    dg, M = nodes[head]; global head += 1
    for t1 in 1:M.ne
        res = deform_edge(E, M, t1, dg; seen_walls=seen)
        res.status == :ok || continue
        k, m, shape = wall_stats(res)
        global nwall += 1
        res.balanced || (global unbalanced += 1)
        global anomalies += length(res.anomalies)
        hist[(k, m, shape)] = get(hist, (k, m, shape), 0) + 1
        for ch in res.chambers                      # new chambers (the enumeration itself)
            haskey(index, ch.digest) && continue
            add!(dtm_to_gluing(ch.Tp, ch.Gp, d), ch.digest)
        end
        W = res.wall
        push!(pending_w, (nwall, TM.digest_bytes(res.wall_digest), k, res.valw, string(W.label), length(res.uniq), shape, m,
                          Int(res.balanced), encode(W.M0)))
        for c in res.uniq
            push!(pending_wc, (nwall, get(index, c.digest, 0), c.ctype, c.sign, Int(abs(c.mult))))
        end
    end
    if length(pending_w) > 20_000 || head > length(nodes)
        flush!()
        println("$(round(time() - t0, digits=0)) s: processed $(head - 1) / found $(length(nodes)) chambers, $nwall walls, ",
            "unbalanced $unbalanced, anomalies $anomalies, max wall multiplicity $(maximum(x[2] for x in keys(hist); init=0))")
        flush(stdout)
    end
end
flush!()
hs = sort(collect(hist); by=x -> (x[1][1], x[1][2], x[1][3]))
for (key, val) in [("g", g), ("d", d), ("chambers", length(nodes)), ("walls", nwall), ("unbalanced", unbalanced),
                   ("anomalies", anomalies), ("catalan", TM.catalan(g ÷ 2)), ("seconds", round(Int, time() - t0)),
                   ("histogram kind:mult:shape=count", join(["$(k[1]):$(k[2]):$(k[3])=$v" for (k, v) in hs], " "))]
    DBInterface.execute(db, "INSERT OR REPLACE INTO summary VALUES (?, ?)", (key, string(val)))
end
println("genus $g: $(length(nodes)) chambers, $nwall walls, unbalanced $unbalanced, Cat = $(TM.catalan(g ÷ 2))")
println("wall multiplicities (kind, mult, shape) => count:")
foreach(x -> println("  ", x[1], " => ", x[2]), hs)
