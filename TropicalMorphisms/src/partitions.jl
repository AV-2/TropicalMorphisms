# Set partitions of the sheets 1:d.
#
# A partition is referred to by its index p in 1:B_d: its rank in the lexicographic order of
# restricted growth strings (the order of the Python prototype, shifted by one). Block b of p is the
# b-th block in order of first appearance, so block 1 always contains sheet 1. Sheet s is bit s-1
# of a block mask.
#
# For d ≤ 8 everything is tabulated (B_8 = 4140, join/meet tables of 4140² entries). For d ≥ 9
# (B_9 = 21147, ..., B_12 = 4213597) nothing is tabulated: a partition's data is obtained by
# unranking and cached for the partitions that actually occur, and join/meet/refinement are computed
# on the fly. Always use the accessor functions (nblocks, block_sizes, block_masks, rgs, pjoin,
# pmeet, refines), which work in both modes.

"""
    PartTable

The set partitions of the sheets `1:d`. Obtain one with [`parttable`](@ref) (cached per `d`).
For d ≤ 8 (`tables = true`) refinement, join and meet are precomputed; for d ≥ 9 they are computed
on demand.
"""
struct PartTable
    d::Int
    n::Int                          # B_d
    tables::Bool
    rgs::Vector{Vector{Int8}}       # rgs[p][s] = block of sheet s            (tables only)
    nb::Vector{Int}                 # number of blocks                         (tables only)
    masks::Vector{Vector{UInt16}}   # masks[p][b] = sheets of block b          (tables only)
    sizes::Vector{Vector{Int}}      # sizes[p][b] = |block b|                  (tables only)
    refines::BitMatrix              # refines[i, j]: i is finer than or equal to j (tables only)
    join::Matrix{Int16}             #                                          (tables only)
    meet::Matrix{Int16}             #                                          (tables only)
    index::Dict{UInt32,Int}         # _rgscode(rgs[p]) => p                    (tables only)
    discrete::Int                   # {1}|{2}|...|{d}
    single::Int                     # {1..d}
    completions::Matrix{Int}        # completions[i, m]: RGS completions of positions i..d with current max m
    cache::Dict{Int,Tuple{Vector{Int8},Vector{UInt16},Vector{Int}}}   # lazy mode: p => (rgs, masks, sizes)
end

const _PARTTABLES = Dict{Int,PartTable}()

"""
    parttable(d) -> PartTable

The cached table of set partitions of `1:d` (`d ≤ 16`).
"""
function parttable(d::Integer)
    get!(_PARTTABLES, Int(d)) do
        _build_parttable(Int(d))
    end
end

function _restricted_growth_strings(d::Int)
    out = Vector{Vector{Int8}}()
    cur = Int8[]
    function rec(i, m)
        if i > d
            push!(out, copy(cur))
            return
        end
        for b in 1:m+1
            push!(cur, Int8(b))
            rec(i + 1, max(m, b))
            pop!(cur)
        end
    end
    rec(1, 0)
    return out
end

# completions[i, m+1] = number of ways to fill positions i..d of an RGS whose first i-1 entries have max m
function _completions(d::Int)
    C = zeros(Int, d + 1, d + 2)
    for m in 0:d+1
        C[d+1, m+1] = 1
    end
    for i in d:-1:1, m in 0:d
        C[i, m+1] = m * C[i+1, m+1] + C[i+1, m+2]
    end
    return C
end

"""Rank (1-based, lexicographic) of a restricted growth string."""
function _rank(PT::PartTable, r::AbstractVector{<:Integer})
    C = PT.completions
    k = 1
    m = 0
    for i in 1:PT.d
        for b in 1:r[i]-1
            k += C[i+1, max(m, b)+1]
        end
        m = max(m, Int(r[i]))
    end
    return k
end

"""The restricted growth string of rank k."""
function _unrank(PT::PartTable, k::Int)
    C = PT.completions
    r = zeros(Int8, PT.d)
    k -= 1
    m = 0
    for i in 1:PT.d
        for b in 1:m+1
            c = C[i+1, max(m, b)+1]
            if k < c
                r[i] = b
                break
            end
            k -= c
        end
        m = max(m, Int(r[i]))
    end
    return r
end

function _build_parttable(d::Int)
    1 <= d <= 16 || throw(ArgumentError("d must be in 1:16, got $d"))
    C = _completions(d)
    n = C[1, 1]
    cache = Dict{Int,Tuple{Vector{Int8},Vector{UInt16},Vector{Int}}}()
    if d >= 9
        PT = PartTable(d, n, false, Vector{Int8}[], Int[], Vector{UInt16}[], Vector{Int}[], falses(0, 0),
            zeros(Int16, 0, 0), zeros(Int16, 0, 0), Dict{UInt32,Int}(), 0, 0, C, cache)
        return PartTable(d, n, false, PT.rgs, PT.nb, PT.masks, PT.sizes, PT.refines, PT.join, PT.meet, PT.index,
            _rank(PT, Int8.(1:d)), 1, C, cache)
    end
    rgs = _restricted_growth_strings(d)
    length(rgs) == n || error("Bell number mismatch")
    index = Dict(_rgscode(r) => i for (i, r) in enumerate(rgs))
    nb = [Int(maximum(r)) for r in rgs]
    masks = [_masks_of(r) for r in rgs]
    sizes = [[count_ones(x) for x in mk] for mk in masks]
    refines = falses(n, n)
    for i in 1:n, j in 1:n
        refines[i, j] = _refines(rgs[i], masks[i], rgs[j])
    end
    join = zeros(Int16, n, n)
    meet = zeros(Int16, n, n)
    for i in 1:n, j in i:n
        meet[i, j] = meet[j, i] = index[_rgscode(_meet_rgs(rgs[i], rgs[j]))]
        join[i, j] = join[j, i] = index[_rgscode(_join_rgs(rgs[i], rgs[j]))]
    end
    discrete = index[_rgscode(Int8.(1:d))]
    single = index[_rgscode(ones(Int8, d))]
    return PartTable(d, n, true, rgs, nb, masks, sizes, refines, join, meet, index, discrete, single, C, cache)
end

function _masks_of(r::Vector{Int8})
    mk = zeros(UInt16, maximum(r))
    for s in eachindex(r)
        mk[r[s]] |= UInt16(1) << (s - 1)
    end
    return mk
end

# i finer than j  <=>  every block of i lies inside a block of j
function _refines(ri::Vector{Int8}, mi::Vector{UInt16}, rj::Vector{Int8})
    for mk in mi
        b = rj[trailing_zeros(mk)+1]
        for s in eachindex(rj)
            (mk >> (s - 1)) & 1 == 1 && rj[s] != b && return false
        end
    end
    return true
end

function _meet_rgs(ri::Vector{Int8}, rj::Vector{Int8})
    lab = zeros(Int8, length(ri))
    _normalize!(lab, [(ri[s], rj[s]) for s in eachindex(ri)])
    return lab
end

function _join_rgs(ri::Vector{Int8}, rj::Vector{Int8})
    d = length(ri)
    par = collect(1:d)
    for r in (ri, rj), s in 2:d, t in 1:s-1
        if r[s] == r[t]
            a, b = _find!(par, s), _find!(par, t)
            a != b && (par[a] = b)
        end
    end
    lab = zeros(Int8, d)
    _normalize!(lab, [_find!(par, s) for s in 1:d])
    return lab
end

_rgscode(r::AbstractVector{<:Integer}) = (c = UInt32(0); for s in eachindex(r); c |= UInt32(r[s] - 1) << (3 * (s - 1)); end; c)

function _find!(par::Vector{Int}, x::Int)
    while par[x] != x
        par[x] = par[par[x]]
        x = par[x]
    end
    return x
end

# relabel arbitrary block labels into a restricted growth string, in place
function _normalize!(lab::Vector{Int8}, labels)
    n = 0
    for (s, x) in enumerate(labels)
        lab[s] = 0
        for t in 1:s-1
            if labels[t] == x
                lab[s] = lab[t]
                break
            end
        end
        if lab[s] == 0
            n += 1
            lab[s] = n
        end
    end
    return lab
end

# ---------------------------------------------------------------------------------------------
# accessors (both modes)

function _lazy(PT::PartTable, p::Integer)
    get!(PT.cache, Int(p)) do
        r = _unrank(PT, Int(p))
        mk = _masks_of(r)
        (r, mk, [count_ones(x) for x in mk])
    end
end

"""Block of each sheet (restricted growth string) of partition `p`."""
rgs(PT::PartTable, p::Integer) = PT.tables ? PT.rgs[p] : _lazy(PT, p)[1]
"""Sheet masks of the blocks of `p`, in block order."""
block_masks(PT::PartTable, p::Integer) = PT.tables ? PT.masks[p] : _lazy(PT, p)[2]
"""Sizes of the blocks of `p`, in block order."""
block_sizes(PT::PartTable, p::Integer) = PT.tables ? PT.sizes[p] : _lazy(PT, p)[3]
"""Number of blocks of `p`."""
nblocks(PT::PartTable, p::Integer) = PT.tables ? PT.nb[p] : length(_lazy(PT, p)[2])

"""Whether `p` is finer than or equal to `q`."""
refines(PT::PartTable, p::Integer, q::Integer) =
    PT.tables ? PT.refines[p, q] : _refines(rgs(PT, p), block_masks(PT, p), rgs(PT, q))
"""Join (finest common coarsening) of `p` and `q`."""
pjoin(PT::PartTable, p::Integer, q::Integer) =
    PT.tables ? Int(PT.join[p, q]) : _rank(PT, _join_rgs(rgs(PT, p), rgs(PT, q)))
"""Meet (coarsest common refinement) of `p` and `q`."""
pmeet(PT::PartTable, p::Integer, q::Integer) =
    PT.tables ? Int(PT.meet[p, q]) : _rank(PT, _meet_rgs(rgs(PT, p), rgs(PT, q)))

"""
    partition_index(PT, labels) -> Int

Index of the partition in which sheets `s` and `t` share a block iff `labels[s] == labels[t]`.
"""
function partition_index(PT::PartTable, labels)
    lab = zeros(Int8, PT.d)
    _normalize!(lab, collect(labels))
    return PT.tables ? PT.index[_rgscode(lab)] : _rank(PT, lab)
end

"""
    partition_from_blocks(PT, blocks) -> Int

Index of the partition with the given blocks (iterables of sheets in `1:d`); sheets not mentioned are singletons.
"""
function partition_from_blocks(PT::PartTable, blocks)
    lab = collect(1:PT.d)
    for B in blocks
        isempty(B) && continue
        m = minimum(B)
        for s in B
            lab[s] = m
        end
    end
    return partition_index(PT, lab)
end

"""
    blocks(PT, p) -> Vector{Vector{Int}}

The blocks of partition `p` as sorted sheet lists, in block order.
"""
blocks(PT::PartTable, p::Integer) = [[s for s in 1:PT.d if (mk >> (s - 1)) & 1 == 1] for mk in block_masks(PT, p)]

block_string(PT::PartTable, p::Integer) = join((join(string.(B)) for B in blocks(PT, p)), "|")

"""
    blockcounts(PT, f, c) -> Vector{Int}

Number of blocks of the finer partition `f` inside each block of `c`.
"""
function blockcounts(PT::PartTable, f::Integer, c::Integer)
    cnt = zeros(Int, nblocks(PT, c))
    rc = rgs(PT, c)
    for mk in block_masks(PT, f)
        cnt[rc[trailing_zeros(mk)+1]] += 1
    end
    return cnt
end
