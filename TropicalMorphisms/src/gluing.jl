# Gluing data M = (T, d, ~): a tree T with a set partition of the sheets 1:d at every vertex and edge.

"""
    GluingDatum

A tree `T` with vertices `1:nv` and edges `1:ne` (`ends[t] = (a, b)`), and partition indices
(into `parttable(d)`) `pv[v]` at every vertex and `pe[t]` at every edge.
"""
struct GluingDatum
    d::Int
    nv::Int
    ne::Int
    ends::Vector{Tuple{Int,Int}}
    pv::Vector{Int}
    pe::Vector{Int}
end

"""A plain tree (used for regrown trees): vertices `1:nv`, edges `1:ne`, `ends[t] = (a, b)`."""
struct Tree
    nv::Int
    ne::Int
    ends::Vector{Tuple{Int,Int}}
end

Tree(M::GluingDatum) = Tree(M.nv, M.ne, M.ends)

const TreeLike = Union{Tree,GluingDatum}

function nleaves(T::Tree)
    val = zeros(Int, T.nv)
    for (a, b) in T.ends
        val[a] += 1
        val[b] += 1
    end
    return count(==(1), val)
end

Base.:(==)(M::GluingDatum, N::GluingDatum) =
    M.d == N.d && M.nv == N.nv && M.ends == N.ends && M.pv == N.pv && M.pe == N.pe
Base.hash(M::GluingDatum, h::UInt) = hash((M.d, M.ends, M.pv, M.pe), h)

"""
    incidence(M) -> Vector{Vector{Int}}

The edges of `T` at each vertex.
"""
function incidence(M::GluingDatum)
    inc = [Int[] for _ in 1:M.nv]
    for (t, (a, b)) in enumerate(M.ends)
        push!(inc[a], t)
        push!(inc[b], t)
    end
    return inc
end

valencies(M::GluingDatum) = (val = zeros(Int, M.nv); for (a, b) in M.ends; val[a] += 1; val[b] += 1; end; val)

"""Number of leaves l(T)."""
nleaves(M::GluingDatum) = count(==(1), valencies(M))

"""Genus of the graph G(M): |E(G)| - |V(G)| + 1."""
genus(M::GluingDatum, PT::PartTable=parttable(M.d)) =
    sum(nblocks(PT, p) for p in M.pe) - sum(nblocks(PT, p) for p in M.pv) + 1

"""
    validity_errors(M) -> Vector{String}

Checks that `M` is a gluing datum of a DT-morphism: `T` is a tree, each edge partition refines the
partitions at both ends, `G(M)` is connected, and the local Riemann–Hurwitz numbers
r(A) = 2(m(A)-1) - Σ_{e∋A} (m(e)-1) are nonnegative. Returns the list of violations (empty if valid).
"""
function validity_errors(M::GluingDatum, PT::PartTable=parttable(M.d))
    err = String[]
    M.ne == M.nv - 1 || push!(err, "T has $(M.nv) vertices and $(M.ne) edges")
    # T connected
    inc = incidence(M)
    seen = falses(M.nv)
    stack = [1]
    seen[1] = true
    while !isempty(stack)
        v = pop!(stack)
        for t in inc[v]
            a, b = M.ends[t]
            w = a == v ? b : a
            seen[w] || (seen[w] = true; push!(stack, w))
        end
    end
    all(seen) || push!(err, "T is not connected")
    for (t, (a, b)) in enumerate(M.ends)
        refines(PT, M.pe[t], M.pv[a]) || push!(err, "edge $t does not refine vertex $a")
        refines(PT, M.pe[t], M.pv[b]) || push!(err, "edge $t does not refine vertex $b")
    end
    isempty(err) || return err
    G = build_graph(M, PT)
    is_connected(G) || push!(err, "G is not connected")
    any(<(0), r_values(G)) && push!(err, "negative local Riemann-Hurwitz number")
    return err
end

# ---------------------------------------------------------------------------------------------
# compact byte encoding

"""Bytes per partition index in the compact encoding: 1 (d ≤ 6), 2 (d ≤ 9), 3 (d ≤ 12), 4."""
function index_width(d::Integer)
    n = parttable(d).n
    return n <= 256 ? 1 : n <= 65536 ? 2 : n <= 2^24 ? 3 : 4
end

"""
    encode(M) -> Vector{UInt8}

Compact encoding `[d, nv, ne, ends..., pv..., pe...]`, all 0-based. Partition indices take
`index_width(d)` bytes, little-endian; with one byte (d ≤ 6) this is the Python prototype's blob.
"""
function encode(M::GluingDatum)
    w = index_width(M.d)
    b = UInt8[M.d, M.nv, M.ne]
    for (a, c) in M.ends
        push!(b, a - 1, c - 1)
    end
    for p in Iterators.flatten((M.pv, M.pe)), k in 0:w-1
        push!(b, ((p - 1) >> (8k)) & 0xff)
    end
    return b
end

"""
    decode(b) -> GluingDatum

Inverse of [`encode`](@ref); also reads the Python prototype's `datum` blobs.
"""
function decode(b::AbstractVector{UInt8})
    d, nv, ne = Int(b[1]), Int(b[2]), Int(b[3])
    ends = [(Int(b[4+2i]) + 1, Int(b[5+2i]) + 1) for i in 0:ne-1]
    o = 4 + 2ne
    w = index_width(d)
    vals = [sum(Int(b[o+w*i+k]) << (8k) for k in 0:w-1) + 1 for i in 0:nv+ne-1]
    return GluingDatum(d, nv, ne, ends, vals[1:nv], vals[nv+1:end])
end

"""
    relabel(M, σ, π) -> GluingDatum

The same morphism with sheets renamed by the permutation `σ` of `1:d` and tree vertices renamed
by the permutation `π` of `1:nv` (`π[v]` is the new name of `v`). Edge order is kept. Used in tests
of canonical forms.
"""
function relabel(M::GluingDatum, σ::AbstractVector{<:Integer}, π::AbstractVector{<:Integer})
    PT = parttable(M.d)
    rp(p) = (lab = zeros(Int, M.d); r = rgs(PT, p); for s in 1:M.d; lab[σ[s]] = r[s]; end; partition_index(PT, lab))
    pv = zeros(Int, M.nv)
    for v in 1:M.nv
        pv[π[v]] = rp(M.pv[v])
    end
    ends = [(π[a], π[b]) for (a, b) in M.ends]
    return GluingDatum(M.d, M.nv, M.ne, ends, pv, [rp(p) for p in M.pe])
end

function Base.show(io::IO, M::GluingDatum)
    PT = parttable(M.d)
    print(io, "GluingDatum(d=$(M.d); ")
    print(io, join(("$t:($a,$b)" for (t, (a, b)) in enumerate(M.ends)), " "))
    print(io, "; V ", join(("$v:" * block_string(PT, p) for (v, p) in enumerate(M.pv) if p != PT.discrete), " "))
    print(io, "; E ", join(("$t:" * block_string(PT, p) for (t, p) in enumerate(M.pe) if p != PT.discrete), " "))
    print(io, ")")
end
