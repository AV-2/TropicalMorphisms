# Fixtures for the Rust port of engine A (rust/tm, `tm-deform-check`):
# deform_edge on every edge of sampled chambers, with everything it returns, in both digest versions.
#
#   julia --project=TropicalMorphisms TropicalMorphisms/scripts/export_deform_fixtures.jl OUT.jsonl
#         [--census results/walls/walls_g6.sqlite] [--shards shards --d 5 --per-shard 1] [--n 100] [--seed 1]
#
# --n: chambers from the census, and shards sampled (each giving --per-shard nodes).
#
# One JSON line per chamber: {"g", "datum" (hex), "self_v1", "self_v2", "edges": [...]}, one entry per edge
# t1 (0-based) with status ("ok", "drop"), valw, kind, label, wall digests v1 and v2, ncand, the chambers in
# the order found ([digest v1, digest v2, ctype, sign, |Mult|, S (0-based), newcol, number of anomalies, the datum
# a shard stores for it (encode ∘ dtm_to_gluing)]),
# uniq (0-based indices into chambers), balanced, anomalies. deform_edge runs without wall cache and
# without type filter, in this process's digest version (both versions are exported for every digest).
using TropicalMorphisms, SQLite, DBInterface, Random, JSON3
const TM = TropicalMorphisms

function opt(name, default)
    i = findfirst(==(name), ARGS)
    i === nothing ? default : ARGS[i+1]
end
out = ARGS[1]
n = parse(Int, opt("--n", "100")); rng = Xoshiro(parse(Int, opt("--seed", "1")))
hx(d::UInt128) = bytes2hex(TM.digest_bytes(d))
v1(T, G) = canonize(first(morphism_graph(T, G))).digest
v2(T, G) = morphism_digest_v2(T, G)

function sample(db, table, n, rng)
    m = first([r[1] for r in DBInterface.execute(db, "SELECT max(id) FROM $table")])
    out = Vector{UInt8}[]
    for id in unique(rand(rng, 1:m, 3n))
        for r in DBInterface.execute(db, "SELECT datum FROM $table WHERE id=?", (id,))
            push!(out, Vector{UInt8}(r[1]))
        end
        length(out) >= n && break
    end
    return out
end

datums = Vector{UInt8}[]
if (c = opt("--census", "")) != ""
    let db = SQLite.DB("file:$c?mode=ro")
        append!(datums, sample(db, "chamber", n, rng)); close(db)
    end
end
if (dir = opt("--shards", "")) != ""
    d = parse(Int, opt("--d", "5")); k = parse(Int, opt("--per-shard", "1"))
    files = filter(f -> endswith(f, ".sqlite"), readdir(joinpath(dir, "d$d")))
    for f in shuffle(rng, files)[1:min(end, n)]
        let db = SQLite.DB("file:$(joinpath(dir, "d$d", f))?mode=ro")
            append!(datums, sample(db, "node", k, rng)); close(db)
        end
    end
end

engines = Dict{Int,Any}()
open(out, "w") do io
    for datum in datums
        M = decode(datum); g = genus(M)
        E = get!(() -> EngineA(g), engines, g)
        G = analyze_graph(M)
        s1, s2 = v1(M, G), v2(M, G)
        selfd = DIGEST_VERSION[] == 2 ? s2 : s1
        edges = []
        for t1 in 1:M.ne
            res = deform_edge(E, M, t1, selfd)
            if res.status != :ok
                push!(edges, Dict("t1" => t1 - 1, "status" => String(res.status), "valw" => res.valw))
                continue
            end
            W = res.wall
            chs = [[hx(v1(ch.Tp, ch.Gp)), hx(v2(ch.Tp, ch.Gp)), ch.ctype, ch.sign, Int(ch.mult), ch.S .- 1, ch.newcol,
                    length(ch.anomaly), bytes2hex(encode(dtm_to_gluing(ch.Tp, ch.Gp, M.d)))] for ch in res.chambers]
            uniq = [findfirst(x -> x === c, res.chambers) - 1 for c in res.uniq]
            push!(edges, Dict("t1" => t1 - 1, "status" => "ok", "valw" => res.valw, "kind" => String(W.kind),
                "label" => [W.label[1], String(W.label[2]), W.label[3], W.label[4]],
                "wall_v1" => hx(v1(W.M0, W.G0)), "wall_v2" => hx(v2(W.M0, W.G0)), "ncand" => res.ncand,
                "chambers" => chs, "uniq" => uniq, "balanced" => res.balanced, "anomalies" => res.anomalies))
        end
        JSON3.write(io, Dict("g" => g, "datum" => bytes2hex(datum), "self_v1" => hx(s1), "self_v2" => hx(s2), "edges" => edges))
        write(io, '\n')
    end
end
println("$(length(datums)) chambers -> $out")
