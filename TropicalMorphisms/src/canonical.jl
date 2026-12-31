# Canonical forms with nauty (dense mode, 64-bit words, nauty_jll's thread-local build).
#
# A labelled graph is canonized by `densenauty` with the vertex partition given by the labels:
# cells are the label classes in increasing label order. The digest is the first 128 bits of the
# SHA-256 of (n, the label sequence in canonical order, the canonical adjacency words). Two labelled
# graphs have the same digest iff they are isomorphic by a label-preserving isomorphism (up to SHA
# collisions, which the tiered checks in `iso.jl` guard against by verifying certificates).
#
# The workspace is a per-process global: this module is not thread-safe. Parallelism is by
# processes (Distributed), never by threads.

const WORDSIZE = 64

mutable struct NautyOptionBlk          # optionblk of nauty.h (2.8)
    getcanon::Cint
    digraph::Cint
    writeautoms::Cint
    writemarkers::Cint
    defaultptn::Cint
    cartesian::Cint
    linelength::Cint
    outfile::Ptr{Cvoid}
    userrefproc::Ptr{Cvoid}
    userautomproc::Ptr{Cvoid}
    userlevelproc::Ptr{Cvoid}
    usernodeproc::Ptr{Cvoid}
    usercanonproc::Ptr{Cvoid}
    invarproc::Ptr{Cvoid}
    tc_level::Cint
    mininvarlevel::Cint
    maxinvarlevel::Cint
    invararg::Cint
    dispatch::Ptr{Cvoid}
    schreier::Cint
    extra_options::Ptr{Cvoid}
end

mutable struct NautyStatsBlk           # statsblk of nauty.h
    grpsize1::Cdouble
    grpsize2::Cint
    numorbits::Cint
    numgenerators::Cint
    errstatus::Cint
    numnodes::Culong
    numbadleaves::Culong
    maxlevel::Cint
    tctotal::Culong
    canupdates::Culong
    invapplics::Culong
    invsuccesses::Culong
    invarsuclevel::Cint
    NautyStatsBlk() = new(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
end

const _OPTIONS = Ref{NautyOptionBlk}()
const _AUTOM_CB = Ref{Ptr{Cvoid}}(C_NULL)
const _GENERATORS = Vector{Vector{Int}}()
const _COLLECT_GENERATORS = Ref(false)

function _autom_callback(count::Cint, perm::Ptr{Cint}, orbits::Ptr{Cint}, numorbits::Cint,
    stabvertex::Cint, n::Cint)::Cvoid
    if _COLLECT_GENERATORS[]
        p = Vector{Int}(undef, n)
        for i in 1:n
            p[i] = unsafe_load(perm, i) + 1
        end
        push!(_GENERATORS, p)
    end
    return nothing
end

function _init_nauty()
    _AUTOM_CB[] = @cfunction(_autom_callback, Cvoid, (Cint, Ptr{Cint}, Ptr{Cint}, Cint, Cint, Cint))
    dispatch = cglobal((:dispatch_graph, nauty_jll.libnautyTL), Cvoid)
    _OPTIONS[] = NautyOptionBlk(1, 0, 0, 0, 0, 0, 78,
        C_NULL, C_NULL, _AUTOM_CB[], C_NULL, C_NULL, C_NULL, C_NULL,
        100, 0, 1, 0, dispatch, 0, C_NULL)
    return nothing
end

"""
    LabelledGraph(n)

Undirected simple graph on `1:n` with integer vertex labels, in nauty's dense bit format.
Add edges with [`add_edge!`](@ref).
"""
struct LabelledGraph
    n::Int
    m::Int                    # words per row
    words::Vector{UInt64}
    labels::Vector{Int}
end

LabelledGraph(n::Int) = (m = max(1, cld(n, WORDSIZE)); LabelledGraph(n, m, zeros(UInt64, n * m), zeros(Int, n)))

@inline _bit(j::Int) = UInt64(1) << (WORDSIZE - 1 - ((j - 1) % WORDSIZE))
@inline _word(X::LabelledGraph, i::Int, j::Int) = (i - 1) * X.m + (j - 1) ÷ WORDSIZE + 1

function add_edge!(X::LabelledGraph, i::Int, j::Int)
    i == j && throw(ArgumentError("loops are not allowed"))
    X.words[_word(X, i, j)] |= _bit(j)
    X.words[_word(X, j, i)] |= _bit(i)
    return X
end

has_edge(X::LabelledGraph, i::Int, j::Int) = X.words[_word(X, i, j)] & _bit(j) != 0

"""Result of [`canonize`](@ref)."""
struct CanonResult
    digest::UInt128
    lab::Vector{Int}                  # lab[k] = vertex placed at canonical position k
    grpsize::Float64                  # |Aut|
    orbits::Vector{Int}               # orbit representative of each vertex
    generators::Vector{Vector{Int}}   # generators of Aut (if requested)
end

"""
    canonize(X; generators=false) -> CanonResult

Canonical labelling of the labelled graph `X` by nauty, its digest, |Aut(X)|, orbits and
(optionally) generators of Aut(X).
"""
function canonize(X::LabelledGraph; generators::Bool=false)
    n, m = X.n, X.m
    lab = Vector{Cint}(undef, n)
    ptn = zeros(Cint, n)
    order = sortperm(X.labels)       # stable: by label, then vertex
    for k in 1:n
        lab[k] = order[k] - 1
    end
    for k in 1:n-1
        ptn[k] = X.labels[order[k]] == X.labels[order[k+1]] ? 1 : 0
    end
    orbits = zeros(Cint, n)
    canong = zeros(UInt64, n * m)
    stats = NautyStatsBlk()
    empty!(_GENERATORS)
    _COLLECT_GENERATORS[] = generators
    if n > 0
        @ccall nauty_jll.libnautyTL.densenauty(X.words::Ptr{UInt64}, lab::Ptr{Cint}, ptn::Ptr{Cint},
            orbits::Ptr{Cint}, _OPTIONS[]::Ref{NautyOptionBlk}, stats::Ref{NautyStatsBlk},
            m::Cint, n::Cint, canong::Ptr{UInt64})::Cvoid
    end
    _COLLECT_GENERATORS[] = false
    stats.errstatus == 0 || error("nauty error status $(stats.errstatus)")
    labj = Int.(lab) .+ 1
    # same bytes as hashing reinterpret(UInt8, ...) views, through plain byte vectors (much faster)
    ctx = SHA.SHA2_256_CTX()
    labs = Int64[X.labels[v] for v in labj]
    SHA.update!(ctx, _bytes([Int64(n)]))
    SHA.update!(ctx, _bytes(labs))
    SHA.update!(ctx, _bytes(canong))
    h = SHA.digest!(ctx)
    digest = reinterpret(UInt128, h[1:16])[1]
    gens = generators ? copy(_GENERATORS) : Vector{Int}[]
    return CanonResult(digest, labj, stats.grpsize1 * 10.0^stats.grpsize2, Int.(orbits) .+ 1, gens)
end

_bytes(v::Vector{T}) where {T<:Union{Int64,UInt64}} = copy(reinterpret(UInt8, v))

"""
    isomorphism_from(c1, c2) -> Vector{Int}

The isomorphism ψ of two graphs with equal digests given by their canonical labellings:
ψ[c1.lab[k]] = c2.lab[k].
"""
function isomorphism_from(c1::CanonResult, c2::CanonResult)
    ψ = zeros(Int, length(c1.lab))
    for k in eachindex(c1.lab)
        ψ[c1.lab[k]] = c2.lab[k]
    end
    return ψ
end

"""
    is_isomorphism(X1, X2, ψ) -> Bool

Independent check that ψ is a label-preserving isomorphism X1 → X2.
"""
function is_isomorphism(X1::LabelledGraph, X2::LabelledGraph, ψ::Vector{Int})
    X1.n == X2.n || return false
    sort(ψ) == 1:X1.n || return false
    all(X1.labels[v] == X2.labels[ψ[v]] for v in 1:X1.n) || return false
    for i in 1:X1.n, j in i+1:X1.n
        has_edge(X1, i, j) == has_edge(X2, ψ[i], ψ[j]) || return false
    end
    return true
end

# ---------------------------------------------------------------------------------------------
# the graphs X(φ), T, (G, m) and H

const KIND_TV = 1
const KIND_TE = 2
const KIND_GV = 3
const KIND_GE = 4
_label(kind, a=0, b=0) = (kind << 40) | (a << 20) | b

"""
    morphism_graph(M, G; reduced=true, tcol=nothing, gcol=nothing) -> (X, gv, ge)

The labelled graph X(φ) of the DT-morphism φ: G → T. Nodes, in this order: vertices of T,
edges of T, vertices of G, edges of G. Adjacency: incidences in T and in G, and every G-node is
joined to its image under φ. Labels: (kind, m). With `reduced = true` only the 2-core of G is
included; for morphisms that satisfy dangling-no-glue (all full-dimensional ones and their limits)
this is still a complete invariant, because the dangling trees are copies of branches of T
determined by the balancing condition.

Optional extra colours, used for relative canonical forms at walls: `tcol[t]` for each edge of T
and `gcol[e]` for each edge of G (nonnegative integers < 2^20).

Returns X and the lists of G-vertices `gv` and G-edges `ge` in node order.
"""
function morphism_graph(M::TreeLike, G::GGraph; reduced::Bool=true,
    tcol::Union{Nothing,AbstractVector{<:Integer}}=nothing,
    gcol::Union{Nothing,AbstractVector{<:Integer}}=nothing)
    gv = reduced ? [x for x in 1:G.nvG if G.alive_v[x]] : collect(1:G.nvG)
    ge = reduced ? [e for e in 1:G.nEG if G.alive_e[e]] : collect(1:G.nEG)
    nv, ne = M.nv, M.ne
    b1 = nv + ne
    b2 = b1 + length(gv)
    X = LabelledGraph(b2 + length(ge))
    node = zeros(Int, G.nvG)
    for (i, x) in enumerate(gv)
        node[x] = b1 + i
    end
    for v in 1:nv
        X.labels[v] = _label(KIND_TV)
    end
    for (t, (a, b)) in enumerate(M.ends)
        X.labels[nv+t] = _label(KIND_TE, tcol === nothing ? 0 : tcol[t])
        add_edge!(X, nv + t, a)
        add_edge!(X, nv + t, b)
    end
    for (i, x) in enumerate(gv)
        X.labels[b1+i] = _label(KIND_GV, G.vm[x])
        add_edge!(X, b1 + i, G.vt[x])
    end
    for (k, e) in enumerate(ge)
        X.labels[b2+k] = _label(KIND_GE, G.em[e], gcol === nothing ? 0 : gcol[e])
        add_edge!(X, b2 + k, node[G.ex[e]])
        add_edge!(X, b2 + k, node[G.ey[e]])
        add_edge!(X, b2 + k, nv + G.et[e])
    end
    return X, gv, ge
end

"""
    morphism_digest(M, G; reduced=true) -> UInt128

Digest of the canonical form of X(φ) (tier 3 of the isomorphism test), in this process's digest version
([`DIGEST_VERSION`](@ref)): node and wall digests. With `reduced = false` or extra colours (relative
digests, never stored) it is always version 1.
"""
function morphism_digest(M::TreeLike, G::GGraph; reduced::Bool=true, kw...)
    reduced && isempty(kw) && DIGEST_VERSION[] == 2 && return morphism_digest_v2(M, G)
    return canonize(first(morphism_graph(M, G; reduced, kw...))).digest
end

"""
    tree_graph(M) -> LabelledGraph

T as a labelled graph (vertices, then subdivision nodes for edges).
"""
function tree_graph(M::GluingDatum)
    X = LabelledGraph(M.nv + M.ne)
    for v in 1:M.nv
        X.labels[v] = _label(KIND_TV)
    end
    for (t, (a, b)) in enumerate(M.ends)
        X.labels[M.nv+t] = _label(KIND_TE)
        add_edge!(X, M.nv + t, a)
        add_edge!(X, M.nv + t, b)
    end
    return X
end

"""
    indexed_graph(G; reduced=true) -> LabelledGraph

(G, m) — or its 2-core — as a labelled graph: vertices labelled by m, a subdivision node labelled
by m for every edge (so parallel edges are allowed).
"""
function indexed_graph(G::GGraph; reduced::Bool=true)
    gv = reduced ? [x for x in 1:G.nvG if G.alive_v[x]] : collect(1:G.nvG)
    ge = reduced ? [e for e in 1:G.nEG if G.alive_e[e]] : collect(1:G.nEG)
    node = zeros(Int, G.nvG)
    for (i, x) in enumerate(gv)
        node[x] = i
    end
    X = LabelledGraph(length(gv) + length(ge))
    for (i, x) in enumerate(gv)
        X.labels[i] = _label(KIND_GV, G.vm[x])
    end
    for (k, e) in enumerate(ge)
        j = length(gv) + k
        X.labels[j] = _label(KIND_GE, G.em[e])
        add_edge!(X, j, node[G.ex[e]])
        add_edge!(X, j, node[G.ey[e]])
    end
    return X
end

"""
    multigraph(nH, edges) -> LabelledGraph

A multigraph with loops as a labelled simple graph: vertices `1:nH` and one subdivision node per
edge; a loop's node is joined to its vertex only.
"""
function multigraph(nH::Int, edges::Vector{Tuple{Int,Int}})
    X = LabelledGraph(nH + length(edges))
    for v in 1:nH
        X.labels[v] = _label(KIND_TV)
    end
    for (i, (a, b)) in enumerate(edges)
        X.labels[nH+i] = _label(KIND_TE)
        add_edge!(X, nH + i, a)
        a != b && add_edge!(X, nH + i, b)
    end
    return X
end

"""Digest of H(M) as an abstract multigraph."""
H_digest(G::GGraph) = canonize(multigraph(H_edge_list(G)...)).digest

# ---------------------------------------------------------------------------------------------
# the digest version of this process

"""
The version of the node and wall digests this process computes ([`morphism_digest`](@ref)): 1 (densenauty
on X(φ), the first version) or 2 (Traces on X(φ) without T-edge nodes, [`canonize_v2`](@ref)). Set when the
package loads: from the environment variable `TM_DIGEST_VERSION`, else from the file `shards/DIGEST_VERSION`
under the working directory, else 1. Every shard
records its version in `meta` (`digest_version`; absent = 1), and [`open_db`](@ref) refuses a shard, or a
data directory, of another version. H digests are always version 1.
"""
const DIGEST_VERSION = Ref(1)

function _init_digest_version()
    v = get(ENV, "TM_DIGEST_VERSION", "")
    f = joinpath("shards", "DIGEST_VERSION")
    isempty(v) && isfile(f) && (v = strip(read(f, String)))
    DIGEST_VERSION[] = isempty(v) ? 1 : parse(Int, v)
    DIGEST_VERSION[] in (1, 2) || error("unknown digest version $(DIGEST_VERSION[])")
    return nothing
end

"""The digest version of the data directory `dir`: its file `DIGEST_VERSION` (absent = 1)."""
function dir_digest_version(dir::AbstractString)
    f = joinpath(dir, "DIGEST_VERSION")
    return isfile(f) ? parse(Int, strip(read(f, String))) : 1
end

# ---------------------------------------------------------------------------------------------
# digest v2: Traces on X(φ) without its T-edge nodes,
# hashed compactly. Bit-identical to the Rust port (`tm::canon`, `Canonizer::v2` and `v2_bytes`).
# Only node and wall digests move to v2; H digests (shard names, catalogue, type graph) stay v1.

struct _TracesOptions          # TracesOptions of traces.h (2.8.9)
    getcanon::Cint
    writeautoms::Cint
    cartesian::Cint
    digraph::Cint
    defaultptn::Cint
    linelength::Cint
    outfile::Ptr{Cvoid}
    strategy::Cint
    verbosity::Cint
    generators::Ptr{Cvoid}
    userautomproc::Ptr{Cvoid}
    reserved::Ptr{Cvoid}
    weighted::Cint
end

mutable struct _TracesStats            # TracesStats of traces.h
    grpsize1::Cdouble
    grpsize2::Cint
    numgenerators::Cint
    numorbits::Cint
    treedepth::Cint
    canupdates::Cint
    errstatus::Cint
    numnodes::Culong
    interrupted::Culong
    peaknodes::Culong
    _TracesStats() = new(0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
end

mutable struct _SparseGraph            # sparsegraph of nausparse.h
    nde::Csize_t
    v::Ptr{Csize_t}
    nv::Cint
    d::Ptr{Cint}
    e::Ptr{Cint}
    w::Ptr{Cvoid}
    vlen::Csize_t
    dlen::Csize_t
    elen::Csize_t
    wlen::Csize_t
end

function _traces_autom(count::Cint, perm::Ptr{Cint}, n::Cint)::Cvoid
    if _COLLECT_GENERATORS[]
        p = Vector{Int}(undef, n)
        for i in 1:n
            p[i] = unsafe_load(perm, i) + 1
        end
        push!(_GENERATORS, p)
    end
    return nothing
end

const _TRACES_CB = Ref{Ptr{Cvoid}}(C_NULL)

"""
    canonize_v2(X; generators=false) -> CanonResult

Digest v2 of the labelled graph `X`: Traces with the label classes as the ordered initial partition
(as [`canonize`](@ref)); the digest is the first 128 bits of SHA-256 of UInt32 n, the labels in
canonical order as runs (Int64 label, UInt32 length), and, for each canonical vertex i, UInt16 the
number of its neighbours j > i followed by those j ascending as UInt16 (0-based), all little-endian.
|Aut| and the generators (if requested) come from the same Traces call.
"""
function canonize_v2(X::LabelledGraph; generators::Bool=false)
    n = X.n
    n < 2^16 || throw(ArgumentError("digest v2 needs fewer than 65536 vertices"))
    # sparse input, adjacency lists ascending (0-based)
    deg = zeros(Cint, n)
    adjs = [Cint[] for _ in 1:n]
    for i in 1:n, w in 1:X.m           # bits in nauty's order: the leading bit is the smallest vertex
        x = X.words[(i-1)*X.m+w]
        while x != 0
            lz = leading_zeros(x)
            push!(adjs[i], (w - 1) * WORDSIZE + lz)
            x &= ~(UInt64(1) << (WORDSIZE - 1 - lz))
        end
    end
    v = zeros(Csize_t, n)
    e = Cint[]
    for i in 1:n
        v[i] = length(e)
        deg[i] = length(adjs[i])
        append!(e, adjs[i])
    end
    nde = length(e)
    cv = zeros(Csize_t, n); cd = zeros(Cint, n); ce = zeros(Cint, nde)
    lab = Vector{Cint}(undef, n)
    ptn = zeros(Cint, n)
    order = sortperm(X.labels)       # stable: by label, then vertex
    for k in 1:n
        lab[k] = order[k] - 1
    end
    for k in 1:n-1
        ptn[k] = X.labels[order[k]] == X.labels[order[k+1]] ? 1 : 0
    end
    orbits = zeros(Cint, n)
    stats = _TracesStats()
    empty!(_GENERATORS)
    _COLLECT_GENERATORS[] = generators
    if _TRACES_CB[] == C_NULL
        _TRACES_CB[] = @cfunction(_traces_autom, Cvoid, (Cint, Ptr{Cint}, Cint))
    end
    GC.@preserve v deg e cv cd ce begin
        sg = _SparseGraph(nde, pointer(v), n, pointer(deg), pointer(e), C_NULL, n, n, nde, 0)
        cg = _SparseGraph(nde, pointer(cv), n, pointer(cd), pointer(ce), C_NULL, n, n, nde, 0)
        opts = _TracesOptions(1, 0, 0, 0, 0, 0, C_NULL, 0, 0, C_NULL, generators ? _TRACES_CB[] : C_NULL, C_NULL, 0)
        if n > 0
            @ccall nauty_jll.libnautyTL.Traces(sg::Ref{_SparseGraph}, lab::Ptr{Cint}, ptn::Ptr{Cint},
                orbits::Ptr{Cint}, opts::Ref{_TracesOptions}, stats::Ref{_TracesStats},
                cg::Ref{_SparseGraph})::Cvoid
            (cg.v == pointer(cv) && cg.d == pointer(cd) && cg.e == pointer(ce)) || error("Traces reallocated the canonical graph")
            @ccall nauty_jll.libnautyTL.sortlists_sg(cg::Ref{_SparseGraph})::Cvoid
        end
    end
    _COLLECT_GENERATORS[] = false
    stats.errstatus == 0 || error("Traces error status $(stats.errstatus)")
    io = IOBuffer()
    write(io, UInt32(n))
    k = 1
    while k <= n
        l = X.labels[lab[k]+1]
        j = k + 1
        while j <= n && X.labels[lab[j]+1] == l
            j += 1
        end
        write(io, Int64(l), UInt32(j - k))
        k = j
    end
    for i in 1:n
        nb = @view ce[cv[i]+1:cv[i]+cd[i]]
        up = count(<=(i - 1), nb)          # sorted: the neighbours j ≤ i come first
        write(io, UInt16(length(nb) - up))
        for j in up+1:length(nb)
            write(io, UInt16(nb[j]))
        end
    end
    h = SHA.sha256(take!(io))
    digest = reinterpret(UInt128, h[1:16])[1]
    gens = generators ? copy(_GENERATORS) : Vector{Int}[]
    grp = n == 0 ? 1.0 : stats.grpsize1 * 10.0^stats.grpsize2
    return CanonResult(digest, Int.(lab) .+ 1, grp, Int.(orbits) .+ 1, gens)
end

"""
    morphism_graph_v2(M, G) -> (X, gv, ge)

X(φ) for digest v2: the reduced graph without T-edge nodes. T is a simple tree, so each T-edge is
the pair of its ends, joined directly, and the T-edge under a G-edge is the one between the
T-vertices under its ends. Nodes: T-vertices, 2-core G-vertices, 2-core G-edges; labels as in
[`morphism_graph`](@ref).
"""
function morphism_graph_v2(M::TreeLike, G::GGraph)
    gv = [x for x in 1:G.nvG if G.alive_v[x]]
    ge = [e for e in 1:G.nEG if G.alive_e[e]]
    nv = M.nv
    b1 = nv
    b2 = b1 + length(gv)
    X = LabelledGraph(b2 + length(ge))
    node = zeros(Int, G.nvG)
    for (i, x) in enumerate(gv)
        node[x] = b1 + i
    end
    for v in 1:nv
        X.labels[v] = _label(KIND_TV)
    end
    for (a, b) in M.ends
        add_edge!(X, a, b)
    end
    for (i, x) in enumerate(gv)
        X.labels[b1+i] = _label(KIND_GV, G.vm[x])
        add_edge!(X, b1 + i, G.vt[x])
    end
    for (k, e) in enumerate(ge)
        X.labels[b2+k] = _label(KIND_GE, G.em[e])
        add_edge!(X, b2 + k, node[G.ex[e]])
        add_edge!(X, b2 + k, node[G.ey[e]])
    end
    return X, gv, ge
end

"""Digest v2 of the morphism (`morphism_digest` is v1)."""
morphism_digest_v2(M::TreeLike, G::GGraph) = canonize_v2(first(morphism_graph_v2(M, G))).digest
