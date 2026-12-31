# Walls on boundary faces per chamber of a complete shard (a non-loop edge of H mapping onto a single
# edge of T: shrinking that edge collapses the H-edge and the source changes type). A chamber with none
# can only be found by exploration, never by transfer across boundary faces. Writes the histogram to
# typegraph.sqlite (table nwall_stats) and prints a summary line.
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/boundary_walls.jl --dir shards SHARD
#
# Transferred shards record the count of every chamber at insertion (table nwall); for the others every
# chamber is decoded and analysed (about 0.04 ms per chamber).
using TropicalMorphisms, SQLite, DBInterface
const TM = TropicalMorphisms
rows(db, q, p=()) = [NamedTuple(r) for r in DBInterface.execute(db, q, p)]

dir = abspath(ARGS[findfirst(==("--dir"), ARGS)+1])
sid = parse(Int, ARGS[end])
t0 = time()
cat = SQLite.DB("file:$(joinpath(dir, "catalog.sqlite"))?mode=ro")
sh = only(rows(cat, "SELECT file, hdigest, d FROM shard WHERE id=?", (sid,)))
db = SQLite.DB("file:$(joinpath(dir, sh.file))?mode=ro")
SQLite.busy_timeout(db, 60_000)
n = only(rows(db, "SELECT count(*) AS n FROM node WHERE inH=1")).n
hist = Dict{Int,Int}()
hasnw = !isempty(rows(db, "SELECT name FROM sqlite_master WHERE name='nwall'")) &&
        only(rows(db, "SELECT count(*) AS n FROM nwall")).n == n
if hasnw
    for r in rows(db, "SELECT n AS k, count(*) AS c FROM nwall GROUP BY n")
        hist[Int(r.k)] = Int(r.c)
    end
else
    L = lcm_upto(Int(sh.d))
    k0 = 0
    for r in DBInterface.execute(db, "SELECT datum FROM node WHERE inH=1")
        M = decode(r[1]); G = analyze_graph(M)
        R = row_numerators(G, M.ne, L)
        k = 0
        for (i, h) in enumerate(G.hedges)
            h.x == h.y && continue
            count(!=(0), view(R, i, :)) == 1 && (k += 1)
        end
        hist[k] = get(hist, k, 0) + 1
        global k0 += 1
        k0 % 20000 == 0 && maybe_gc!()
    end
end
close(db)
tg = open_typegraph(dir)
t = only(rows(tg, "SELECT id FROM type WHERE hdigest=?", (sh.hdigest,))).id
h = join(["$k:$c" for (k, c) in sort(collect(hist))], ",")
nmin = isempty(hist) ? 0 : minimum(keys(hist))
DBInterface.execute(tg, "INSERT OR REPLACE INTO nwall_stats(shard, type, n, hist, nmin, zero, t) VALUES (?,?,?,?,?,?,?)",
    (sid, t, n, h, nmin, get(hist, 0, 0), time()))
close(tg)
mean = sum(k * c for (k, c) in hist; init=0) / max(1, n)
println("$(Libc.strftime("%H:%M:%S", time())) shard $sid (type $t): $n chambers, boundary-face walls per chamber ",
    "min $nmin, mean $(round(mean, digits=2)); with none: $(get(hist, 0, 0)); with one: $(get(hist, 1, 0)) ",
    "($(hasnw ? "recorded at insertion" : "scanned"), $(round(time() - t0, digits=1)) s)")
