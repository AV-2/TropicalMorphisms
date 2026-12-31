using TropicalMorphisms
using Test
using Random
import LinearAlgebra
import JSON3

const PROTO = joinpath(@__DIR__, "..", "..", "prototypes")
const FD4_JSONL = joinpath(PROTO, "bruteforce_g4", "fd4.jsonl")

"Gluing datum of a record of the brute-force census (0-based sheets and vertices)."
function census_datum(r)
    d = Int(r.d)
    PT = parttable(d)
    ends = [(Int(e[1]) + 1, Int(e[2]) + 1) for e in r.tree_edges]
    part(bl) = partition_from_blocks(PT, [[Int(s) + 1 for s in B] for B in bl])
    pv = [part(bl) for bl in r.vertex_partitions]
    pe = [part(bl) for bl in r.edge_partitions]
    return GluingDatum(d, length(pv), length(pe), ends, pv, pe)
end

"Permute the edges of T: edge t becomes edge τ[t]."
function permute_edges(M::GluingDatum, τ)
    ends = similar(M.ends)
    pe = similar(M.pe)
    for t in 1:M.ne
        ends[τ[t]] = M.ends[t]
        pe[τ[t]] = M.pe[t]
    end
    return GluingDatum(M.d, M.nv, M.ne, ends, M.pv, pe)
end

random_copy(M, rng) = permute_edges(relabel(M, randperm(rng, M.d), randperm(rng, M.nv)), randperm(rng, M.ne))

@testset "partitions" begin
    for (d, bell) in zip(1:7, (1, 2, 5, 15, 52, 203, 877))
        PT = parttable(d)
        @test PT.n == bell
        @test PT.nb[PT.discrete] == d && PT.nb[PT.single] == 1
        for i in 1:PT.n, j in 1:PT.n
            d <= 5 || break
            @test PT.refines[i, j] == (PT.join[i, j] == j) == (PT.meet[i, j] == i)
        end
    end
    # lazy mode (d ≥ 9) against the tables: same indices and operations
    for d in (5, 6)
        T = parttable(d)
        L = TropicalMorphisms._build_parttable(d)   # tables
        Lz = TropicalMorphisms.PartTable(d, T.n, false, T.rgs, T.nb, T.masks, T.sizes, T.refines, T.join, T.meet,
            T.index, T.discrete, T.single, T.completions, Dict{Int,Tuple{Vector{Int8},Vector{UInt16},Vector{Int}}}())
        @test all(TropicalMorphisms._rank(Lz, T.rgs[p]) == p for p in 1:T.n)
        @test all(rgs(Lz, p) == T.rgs[p] && block_masks(Lz, p) == T.masks[p] && nblocks(Lz, p) == T.nb[p] for p in 1:T.n)
        rng = MersenneTwister(d)
        for _ in 1:2000
            p, q = rand(rng, 1:T.n, 2)
            @test pjoin(Lz, p, q) == pjoin(T, p, q) && pmeet(Lz, p, q) == pmeet(T, p, q) && refines(Lz, p, q) == refines(T, p, q)
        end
    end
    @test parttable(12).n == 4213597 && nblocks(parttable(12), parttable(12).discrete) == 12
    PT = parttable(4)
    p = partition_from_blocks(PT, [[1, 3]])
    @test blocks(PT, p) == [[1, 3], [2], [4]]
    @test block_string(PT, p) == "13|2|4"
    q = partition_from_blocks(PT, [[2, 4]])
    @test blocks(PT, pjoin(PT, p, q)) == [[1, 3], [2, 4]]
    @test blockcounts(PT, PT.discrete, pjoin(PT, p, q)) == [2, 2]
end

@testset "exact determinant" begin
    rng = MersenneTwister(1)
    for n in 1:12, _ in 1:20
        A = rand(rng, -3:3, n, n)
        @test exact_det(A) == round(BigInt, LinearAlgebra.det(big.(A)))
    end
end

records = [JSON3.read(l) for l in eachline(FD4_JSONL)]

@testset "FD_4 census: matrices and multiplicities ($(length(records)) records)" begin
    @test length(records) == 144
    for r in records
        M = census_datum(r)
        @test isempty(validity_errors(M))
        @test genus(M) == 4
        @test decode(encode(M)) == M
        info = fd_analyze(M, 4)
        @test info !== nothing
        info === nothing && continue
        A = edge_length_matrix(info.G, M)
        Arec = [parse(Rational{Int}, replace(String(x), "/" => "//")) for row in r.A for x in row]
        Arec = permutedims(reshape(Arec, M.ne, :))
        @test sort(collect(eachrow(A))) == sort(collect(eachrow(Arec)))
        detA = parse(Rational{BigInt}, replace(String(r.det), "/" => "//"))
        @test abs(info.detB) == abs(detA) * r.D
        @test row_scaling(info) == r.D
        @test info.lT == r.l_T
        @test abs(info.mult) == parse(BigInt, String(r.abs_Mult))
        @test isempty(fd_property_violations(M, info))
        @test 2^tripod_blocks(M, info) == abs(info.mult)
    end
end

@testset "canonical forms" begin
    rng = MersenneTwister(7)
    data = [census_datum(r) for r in records]
    Gs = [analyze_graph(M) for M in data]
    red = [morphism_digest(M, G) for (M, G) in zip(data, Gs)]
    full = [morphism_digest(M, G; reduced=false) for (M, G) in zip(data, Gs)]
    @test length(unique(red)) == 144
    @test length(unique(full)) == 144
    agree = true
    for (i, (M, r)) in enumerate(zip(data, records))
        X, = morphism_graph(M, Gs[i]; reduced=false)
        c = canonize(X; generators=true)
        @test round(Int, c.grpsize) == r.aut_phi_order
        for _ in 1:3
            M2 = random_copy(M, rng)
            G2 = analyze_graph(M2)
            @test morphism_digest(M2, G2) == red[i]
            X2, = morphism_graph(M2, G2; reduced=false)
            c2 = canonize(X2)
            @test c2.digest == full[i]
            @test is_isomorphism(X, X2, isomorphism_from(c, c2))
        end
        for γ in c.generators
            @test is_isomorphism(X, X, γ)
        end
        @test H_digest(Gs[i]) == H_digest(analyze_graph(random_copy(M, rng)))
    end
    # H types: 17 at g = 4
    @test length(unique(H_digest(G) for G in Gs)) == 17
end

@testset "digest v2 (Traces, no T-edge nodes)" begin
    rng = MersenneTwister(11)
    data = [census_datum(r) for r in records]
    Gs = [analyze_graph(M) for M in data]
    v1 = [canonize(first(morphism_graph(M, G))) for (M, G) in zip(data, Gs)]
    v2 = [canonize_v2(first(morphism_graph_v2(M, G)); generators=true) for (M, G) in zip(data, Gs)]
    @test length(unique(c.digest for c in v2)) == 144
    for i in eachindex(data)
        X2, = morphism_graph_v2(data[i], Gs[i])
        @test v2[i].grpsize == v1[i].grpsize
        @test canonize_v2(X2).digest == v2[i].digest          # generators do not change the labelling
        for γ in v2[i].generators
            @test is_isomorphism(X2, X2, γ)
        end
        for _ in 1:3
            M2 = random_copy(data[i], rng)
            @test morphism_digest_v2(M2, analyze_graph(M2)) == v2[i].digest
        end
    end
    # morphism_digest and aut_edge_order follow the process's digest version
    old = DIGEST_VERSION[]
    try
        for i in eachindex(data)
            DIGEST_VERSION[] = 1
            d1, a1 = morphism_digest(data[i], Gs[i]), TropicalMorphisms.aut_edge_order(data[i], Gs[i])
            DIGEST_VERSION[] = 2
            d2, a2 = morphism_digest(data[i], Gs[i]), TropicalMorphisms.aut_edge_order(data[i], Gs[i])
            @test d1 == v1[i].digest && d2 == v2[i].digest && a1 == a2
        end
    finally
        DIGEST_VERSION[] = old
    end
end

@testset "digest versions of shards" begin
    old = DIGEST_VERSION[]
    dir = mktempdir()
    try
        DIGEST_VERSION[] = 2
        write(joinpath(dir, "DIGEST_VERSION"), "2")
        M = caterpillar_seed(4, first(ballot_sequences(4)))
        id, path = create_shard(dir, 3, M, morphism_digest(M, analyze_graph(M)))
        db = open_db(path, TropicalMorphisms.SHARD_SCHEMA)
        @test TropicalMorphisms.meta_value(db, "digest_version") == "2"
        close(db)
        DIGEST_VERSION[] = 1                      # a v1 process refuses the v2 shard and directory
        @test_throws ErrorException open_db(path, TropicalMorphisms.SHARD_SCHEMA)
        rm(joinpath(dir, "DIGEST_VERSION"))       # ... and a v1 directory refuses the v2 shard
        @test_throws ErrorException open_db(path, TropicalMorphisms.SHARD_SCHEMA)
    finally
        DIGEST_VERSION[] = old
        rm(dir; recursive=true)
    end
end

@testset "engine A: FD_4 by wall crossing equals the census" begin
    R = enumerate_fd(4; log_every=0)
    s = enumeration_summary(R)
    @test s.nodes == 144 && s.htypes == 17 && s.walls == 474 && s.drops == 136
    @test s.unbalanced == 0 && s.anomalies == 0
    census = Set(morphism_digest(M, analyze_graph(M)) for M in (census_datum(r) for r in records))
    @test Set(n.digest for n in R.nodes) == census
end

@testset "flip paths, path lifting and fibres over integral points (genus 4)" begin
    R = enumerate_fd(4; log_every=0)
    E = EngineA(4)
    rng = MersenneTwister(4)
    bytype = Dict{UInt128,Vector{GluingDatum}}()
    for n in R.nodes
        push!(get!(bytype, n.H, GluingDatum[]), n.datum)
    end
    for (hd, Ms) in bytype
        nH, edges = H_edge_list(analyze_graph(Ms[1]))
        fl, _ = path_to_caterpillar(nH, edges)
        start, back = reverse_flips(edges, fl)
        es = start
        for f in back
            es = apply_flip(es, f)
        end
        @test es == edges
        pts, edges2, y0, an = lift_to_graph(E, nH, edges, rng)
        @test isempty(an) && edges2 == edges
        @test fibre_sum(pts) == 2
        @test all(H_digest(p.G) == hd for p in pts)
        # every fibre point is one of the FD_4 morphisms of this type
        @test all(p.digest in Set(morphism_digest(M, analyze_graph(M)) for M in Ms) for p in pts)
        # fibres over integral points: total local degree 2
        for _ in 1:5
            y = QQ.(rand(rng, 1:2, 9))
            F = fibre_over(E, pts, y0, y, edges)
            @test sum(f.mult for f in F) == 2
        end
    end
end

@testset "direct local options (paths) agree with the table method on all FD_4 walls" begin
    EA, EB = EngineA(4), EngineA(4; paths=true)
    R = enumerate_fd(4; log_every=0)
    key(c) = (c.digest, c.S, c.ctype, c.newcol, c.sign, c.mult)
    for n in R.nodes, t1 in 1:n.datum.ne
        ra = deform_edge(EA, n.datum, t1, n.digest)
        rb = deform_edge(EB, n.datum, t1, n.digest)
        ra.status == :ok || continue
        @test sort([key(c) for c in ra.uniq]) == sort([key(c) for c in rb.uniq])
    end
end
