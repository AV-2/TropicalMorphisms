# Number of FD_6 morphisms per combinatorial type H (Julia H digests), from the Python prototype's
# complete database prototypes/deformation_bfs/fd_g6.sqlite. Output: data/g6_type_counts.tsv
using TropicalMorphisms, SQLite, DBInterface
db = SQLite.DB(joinpath(@__DIR__, "..", "..", "prototypes", "deformation_bfs", "fd_g6.sqlite"))
counts = Dict{UInt128,Int}()
mults = Dict{UInt128,Dict{Int,Int}}()
n = 0
for r in DBInterface.execute(db, "SELECT datum, mult FROM fd")
    M = decode(r[1])
    h = H_digest(analyze_graph(M))
    counts[h] = get(counts, h, 0) + 1
    global n += 1
end
mkpath(joinpath(@__DIR__, "..", "data"))
open(joinpath(@__DIR__, "..", "data", "g6_type_counts.tsv"), "w") do io
    for (h, c) in sort(collect(counts), by=last)
        println(io, string(h, base=16, pad=32), "\t", c)
    end
end
println("$n morphisms, $(length(counts)) types, min $(minimum(values(counts))), max $(maximum(values(counts)))")
