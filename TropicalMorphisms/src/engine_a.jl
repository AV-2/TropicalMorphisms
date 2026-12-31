# Engine A: the generic deformation step at a codimension-one wall (engine A, part 2).
#
# For a full-dimensional gluing datum M and an edge t1 = {u, v} of T:
#   1. limit M0: contract t1, ~_{w0} = join(~_u, ~_v); if the genus drops this is a boundary face;
#   2. classify the wall: H(M0) trivalent ("T") or with exactly one 4-valent vertex ("N");
#   3. enumerate ALL regrowths of w0 into an edge t1' = {u', v'} (sheet-free, see blowup.jl);
#   4. keep the full-dimensional candidates (H trivalent of genus g, det A ≠ 0);
#   5. identify the adjacent chambers and check balancing:
#        T walls: Σ sign · |Mult| = 0;
#        N walls: equal |Mult|, equal numbers of resolution types I, II, III.
# The chambers adjacent to a wall form a MULTISET: regrowths with different splits S|S' can share
# (type, new column) and are still different. A chamber is keyed by (split, type, new column) and
# regrowths with the same key are identified only if they are isomorphic relative to the labelled
# T' and the rows of H(M0).

"""Settings and caches of engine A for one genus."""
mutable struct EngineA
    g::Int
    d::Int
    PT::PartTable
    L::Int
    prune_cm::Bool          # prune by change-minimality at u', v'
    dng::Bool               # dangling bins and edges have index 1
    reduced::Bool           # canonical form on T and the 2-core of G only
    paths::Bool             # generate local options directly as path cores (any index)
    memo::Dict{LocalMemoKey,Vector{LocalOpt}}
    counters::Dict{Symbol,Int}
end

function EngineA(g::Int; d::Int=g ÷ 2 + 1, prune_cm::Bool=true, dng::Bool=true, reduced::Bool=true,
    paths::Bool=d >= 8)
    return EngineA(g, d, parttable(d), lcm_upto(d), prune_cm, dng, reduced, paths,
        Dict{LocalMemoKey,Vector{LocalOpt}}(), Dict{Symbol,Int}())
end

_count!(E::EngineA, k::Symbol, n::Int=1) = (E.counters[k] = get(E.counters, k, 0) + n)

"""
    limit(M, t1) -> (M0, w0)

The limit of `M` when the edge `t1` shrinks to length 0: `t1`'s second end is merged into the
first, which becomes the vertex `w0` with partition join(~_u, ~_v). Vertex and edge order is
otherwise kept.
"""
function limit(M::GluingDatum, t1::Int)
    PT = parttable(M.d)
    a, b = M.ends[t1]
    vmap = zeros(Int, M.nv)
    k = 0
    for v in 1:M.nv
        v == b && continue
        k += 1
        vmap[v] = k
    end
    vmap[b] = vmap[a]
    iw = vmap[a]
    ends0 = Tuple{Int,Int}[]
    pe0 = Int[]
    for t in 1:M.ne
        t == t1 && continue
        x, y = M.ends[t]
        push!(ends0, (vmap[x], vmap[y]))
        push!(pe0, M.pe[t])
    end
    pv0 = zeros(Int, M.nv - 1)
    for v in 1:M.nv
        v == b || (pv0[vmap[v]] = M.pv[v])
    end
    pv0[iw] = pjoin(PT, M.pv[a], M.pv[b])
    return GluingDatum(M.d, M.nv - 1, M.ne - 1, ends0, pv0, pe0), iw
end

"""A codimension-one wall: the limit M0 with its special vertex w0 and the limit matrix."""
mutable struct Wall
    M0::GluingDatum
    G0::GGraph
    iw::Int
    inc_w::Vector{Int}          # edges of T0 at w0
    valw::Int
    kind::Symbol                # :T trivalent, :N one 4-valent vertex, :X unexpected
    R0::Int                     # number of edges of H(M0)
    rowsL0::Matrix{Int}         # L · (limit edge-length matrix)
    row_of_edge::Vector{Int}    # H(M0)-edge of each G0-edge (0: dangling)
    r0::Vector{Int}
    A_list::Vector{Int}         # G0-vertices above w0
    label::Tuple{Int,Symbol,Int,Int}
    A4edges::Vector{Int}        # the four core edges at the 4-valent vertex (N walls)
end

function wall_stage1(M0::GluingDatum, iw::Int, PT::PartTable)
    G0 = compute_core!(build_graph(M0, PT))
    inc_w = incidence(M0)[iw]
    return Wall(M0, G0, iw, inc_w, length(inc_w), :X, 0, zeros(Int, 0, 0), Int[], Int[], Int[],
        (0, :X, 0, 0), Int[])
end

function wall_stage2!(E::EngineA, W::Wall)
    g = E.g
    G0 = W.G0
    compute_H!(G0)
    nE = length(G0.hedges)
    nvH = length(G0.hv)
    cds = [G0.cd[x] for x in G0.hv]
    if nE == 3g - 3 && nvH == 2g - 2 && all(==(3), cds)
        W.kind = :T
    elseif nE == 3g - 4 && nvH == 2g - 3 && count(==(4), cds) == 1 && all(c -> c in (3, 4), cds)
        W.kind = :N
    else
        W.kind = :X
    end
    W.R0 = nE
    W.rowsL0 = row_numerators(G0, W.M0.ne, E.L)
    roe = zeros(Int, G0.nEG)
    for (i, h) in enumerate(G0.hedges), e in h.path
        roe[e] = i
    end
    W.row_of_edge = roe
    r = r_values(G0)
    W.r0 = r
    best = (-1, -1)
    A4 = 0
    W.A_list = [x for x in 1:G0.nvG if G0.vt[x] == W.iw]
    for x in W.A_list
        nd = G0.alive_v[x] ? G0.cd[x] : 0
        G0.alive_v[x] && (r[x], nd) > best && (best = (r[x], nd))
        G0.alive_v[x] && nd == 4 && (A4 = x)
    end
    W.label = (W.valw, W.kind, best[1], best[2])
    if W.kind == :N
        if A4 == 0
            W.kind = :X
        else
            W.A4edges = sort([e for e in G0.adj[A4] if G0.alive_e[e]])
        end
    end
    return W
end

"""
    splits(k) -> Vector{Tuple{Vector{Int},Vector{Int}}}

Unordered splits of the k edges at w0 into (S, S′) with |S| ≤ |S′| ≤ 2 (S contains the first edge
if |S| = |S′|): S stays at u', S′ moves to v'.
"""
function splits(k::Int)
    out = Tuple{Vector{Int},Vector{Int}}[]
    for bits in 0:(1<<k)-1
        S = [i for i in 1:k if (bits >> (i - 1)) & 1 == 1]
        Sp = [i for i in 1:k if (bits >> (i - 1)) & 1 == 0]
        length(S) > length(Sp) && continue
        length(S) == length(Sp) && bits & 1 == 0 && continue
        length(Sp) > 2 && continue
        push!(out, (S, Sp))
    end
    return out
end

"""Items of the vertex A for a split: non-dangling and dangling G0-edges per position."""
struct AItems
    usig::Vector{Vector{Int}}
    vsig::Vector{Vector{Int}}
    ndU::Vector{Vector{Int}}
    ndV::Vector{Vector{Int}}
    dgU::Vector{Vector{Int}}
    dgV::Vector{Vector{Int}}
end

function a_items(W::Wall, A::Int, S::Vector{Int}, Sp::Vector{Int})
    G0 = W.G0
    k = W.valw
    nd = [Int[] for _ in 1:k]
    dg = [Int[] for _ in 1:k]
    for e in sort(G0.adj[A])
        i = findfirst(==(G0.et[e]), W.inc_w)
        push!(G0.alive_e[e] ? nd[i] : dg[i], e)
    end
    usig = [[G0.em[e] for e in nd[i]] for i in S]
    vsig = [[G0.em[e] for e in nd[i]] for i in Sp]
    return AItems(usig, vsig, nd[S], nd[Sp], dg[S], dg[Sp])
end

"""All choices of one option per vertex with Σ rU == target (change-minimality at u')."""
function gen_combos(optlists::Vector{Vector{LocalOpt}}, target::Union{Int,Nothing})
    n = length(optlists)
    out = Vector{Vector{Int}}()
    if target === nothing
        for c in Iterators.product((1:length(o) for o in optlists)...)
            push!(out, collect(c))
        end
        return out
    end
    sufmin = zeros(Int, n + 1)
    sufmax = zeros(Int, n + 1)
    for i in n:-1:1
        vals = [o.rU for o in optlists[i]]
        sufmin[i] = sufmin[i+1] + minimum(vals)
        sufmax[i] = sufmax[i+1] + maximum(vals)
    end
    cur = Int[]
    function rec(i, s)
        if i > n
            s == target && push!(out, copy(cur))
            return
        end
        for (k, o) in enumerate(optlists[i])
            s2 = s + o.rU
            (s2 + sufmin[i+1] > target || s2 + sufmax[i+1] < target) && continue
            push!(cur, k)
            rec(i + 1, s2)
            pop!(cur)
        end
    end
    rec(1, 0)
    return out
end

"""
    build_regrown(W, S, items, opts) -> (Tp, Gp, att)

The regrown tree T' (new vertex v' = nv0 + 1, new edge t1' = ne0 + 1 from w0 = u' to v') and the
graph G' for a split and a local option per vertex above w0. `att` maps the non-dangling
G0-edges at those vertices to the bin (G'-vertex) they are re-attached to.
"""
function build_regrown(W::Wall, S::Vector{Int}, items::Vector{AItems}, opts::Vector{LocalOpt})
    G0, M0, iw = W.G0, W.M0, W.iw
    nv0, ne0 = M0.nv, M0.ne
    vt, vm = copy(G0.vt), copy(G0.vm)
    ex, ey, et, em = copy(G0.ex), copy(G0.ey), copy(G0.et), copy(G0.em)
    att = Dict{Int,Int}()
    Sedges = Set(W.inc_w[i] for i in S)
    ends = copy(M0.ends)
    vnew = nv0 + 1
    for e in W.inc_w
        e in Sedges && continue
        a, b = ends[e]
        ends[e] = (a == iw ? vnew : a, b == iw ? vnew : b)
    end
    push!(ends, (iw, vnew))
    Tp = Tree(nv0 + 1, ne0 + 1, ends)
    reattach!(e, A, binid) = (ex[e] == A ? (ex[e] = binid) : (ey[e] = binid))
    for (A, o, it) in zip(W.A_list, opts, items)
        th = o.theta
        nU, nV = th.nU, th.nV
        ids = zeros(Int, nU + nV)
        for b in 1:nU+nV
            if b == 1
                ids[b] = A
                vm[A] = th.muU[1]
            else
                push!(vt, b <= nU ? iw : vnew)
                push!(vm, b <= nU ? th.muU[b] : th.muV[b-nU])
                ids[b] = length(vt)
            end
        end
        for (side_nd, side_dg, assign, mu, off) in ((it.ndU, it.dgU, o.uassign, th.muU, 0),
            (it.ndV, it.dgV, o.vassign, th.muV, nU))
            j = 0
            for (pi, lst) in enumerate(side_nd)
                caps = copy(mu)
                for e in lst
                    j += 1
                    b = assign[j]
                    caps[b] -= em[e]
                    att[e] = ids[off+b]
                    reattach!(e, A, ids[off+b])
                end
                dl = side_dg[pi]
                k = 0
                for b in eachindex(mu), _ in 1:caps[b]
                    k += 1
                    reattach!(dl[k], A, ids[off+b])
                end
                k == length(dl) || error("dangling filler count mismatch")
            end
        end
        for (iu, iv, w) in th.edges
            push!(ex, ids[iu])
            push!(ey, ids[nU+iv])
            push!(et, ne0 + 1)
            push!(em, w)
        end
    end
    return Tp, graph_from_lists(vt, vm, ex, ey, et, em), att
end

"""row_numerators for a G-graph over a tree with `ne` edges."""
function row_numerators(G::GGraph, ne::Int, L::Int)
    R = zeros(Int, length(G.hedges), ne)
    for (i, h) in enumerate(G.hedges), e in h.path
        R[i, G.et[e]] += L ÷ G.em[e]
    end
    return R
end

"""A full-dimensional regrowth adjacent to a wall."""
mutable struct Chamber
    Tp::Tree
    Gp::GGraph
    att::Dict{Int,Int}
    S::Vector{Int}
    ctype::Int                  # resolution type 1/2/3 at N walls (0 at T walls)
    newcol::Vector{Int}         # L · (column of t1') in the fixed row order of H(M0)
    detB::Int128                # in fixed coordinates (rows: H(M0) order [+ h1], columns: t1', then E(T0))
    ds::Vector{Int}             # row scalings in fixed row order
    lT::Int
    mult::Int128                # |Mult|
    sign::Int
    amap::Vector{Int}           # H(M0)-row of each H'-edge (R0 + 1 for the new edge at N walls)
    anomaly::Vector{String}
    digest::UInt128
    relcert::UInt128
end

"""
    resolution_type(W, Gp, att) -> Int

At an N wall: the pairing of the four core G0-edges at the 4-valent vertex according to the
H'-vertex where they end: type 1/2/3 if the first edge is paired with the 2nd/3rd/4th; 0 if
undetermined.
"""
function resolution_type(W::Wall, Gp::GGraph, att::Dict{Int,Int})
    nEG0 = W.G0.nEG
    four = W.A4edges
    abins = Set(att[e] for e in four)
    adjn = Dict{Int,Vector{Int}}()
    for e in nEG0+1:Gp.nEG
        push!(get!(adjn, Gp.ex[e], Int[]), Gp.ey[e])
        push!(get!(adjn, Gp.ey[e], Int[]), Gp.ex[e])
    end
    comp = Set{Int}()
    stack = collect(abins)
    while !isempty(stack)
        x = pop!(stack)
        x in comp && continue
        push!(comp, x)
        append!(stack, get(adjn, x, Int[]))
    end
    ends = Dict{Int,Int}()
    for h in Gp.hedges
        orig = [k for (k, e) in enumerate(h.path) if e <= nEG0]
        isempty(orig) && continue
        for e in four
            k = findfirst(==(e), h.path)
            k === nothing && continue
            if k == orig[1] && h.x in comp && (k != orig[end] || !(h.y in comp))
                ends[e] = h.x
            elseif k == orig[end] && h.y in comp
                ends[e] = h.y
            elseif k == orig[1] && h.x in comp
                ends[e] = h.x
            end
        end
    end
    length(ends) == 4 || return 0
    vs = [ends[e] for e in four]
    (length(unique(vs)) == 2 && count(==(vs[1]), vs) == 2) || return 0
    for j in 2:4
        vs[j] == vs[1] && return j - 1
    end
    return 0
end

"""
    eval_candidate(E, W, S, Tp, Gp, att) -> Union{Chamber, Nothing}

The chamber of a regrowth if it is full-dimensional; rows are put in the fixed order of H(M0)
(the new H-edge last at N walls) and columns as (t1', E(T0)), so signs are comparable across the
chambers of one wall.
"""
function eval_candidate(E::EngineA, W::Wall, S::Vector{Int}, Tp::Tree, Gp::GGraph, att::Dict{Int,Int})
    g, L = E.g, E.L
    compute_H!(compute_core!(Gp))
    if !is_trivalent_H(Gp, g)
        _count!(E, :not_trivalent)
        return nothing
    end
    ne0 = Tp.ne - 1
    nrows = 3g - 3
    nEG0 = W.G0.nEG
    R0 = W.R0
    native = row_numerators(Gp, Tp.ne, L)
    amap = zeros(Int, nrows)
    anomaly = String[]
    h1 = 0
    used = falses(R0 + 1)
    for (i, h) in enumerate(Gp.hedges)
        r = 0
        anyold = false
        for e in h.path
            e <= nEG0 || continue
            anyold = true
            rr = W.row_of_edge[e]
            if rr == 0
                push!(anomaly, "H'-edge contains a G-edge dangling in G0")
            elseif r == 0
                r = rr
            elseif r != rr
                push!(anomaly, "H'-edge maps to two H0-edges")
            end
        end
        if !anyold
            if W.kind == :N && h1 == 0
                r = R0 + 1
                h1 = i
            else
                push!(anomaly, "H'-edge entirely above t1'")
            end
        end
        amap[i] = r
        if r > 0
            used[r] && push!(anomaly, "two H'-edges map to the same H0-edge")
            used[r] = true
        end
    end
    expected = R0 + (W.kind == :N ? 1 : 0)
    all(used[1:expected]) || push!(anomaly, "H'-edges do not cover H0-edges")
    fixed = zeros(Int, nrows, ne0 + 1)
    if isempty(anomaly)
        for i in 1:nrows
            fixed[amap[i], 1] = native[i, ne0+1]
            fixed[amap[i], 2:end] = native[i, 1:ne0]
        end
        for r in 1:R0
            if fixed[r, 2:end] != W.rowsL0[r, :]
                push!(anomaly, "limit-matrix mismatch row $r")
                break
            end
        end
        W.kind == :N && any(!=(0), fixed[R0+1, 2:end]) && push!(anomaly, "h1 row has entries outside t1'")
    else
        fixed[:, 1] = native[:, ne0+1]
        fixed[:, 2:end] = native[:, 1:ne0]
    end
    B, ds = scale_rows(fixed, L)
    _count!(E, :det)
    detB = exact_det(B)
    if detB == 0
        _count!(E, :det_zero)
        return nothing
    end
    lT = nleaves(Tp)
    q, rem_ = divrem(abs(detB), Int128(1) << lT)
    rem_ == 0 || push!(anomaly, "Mult not an integer (det B = $detB, l(T) = $lT)")
    ch = Chamber(Tp, Gp, att, S, 0, fixed[:, 1], detB, ds, lT, q, detB > 0 ? 1 : -1, amap, anomaly,
        UInt128(0), UInt128(0))
    if W.kind == :N && isempty(anomaly)
        ch.ctype = resolution_type(W, Gp, att)
        ch.ctype == 0 && push!(anomaly, "resolution type undetermined")
    end
    return ch
end

"""
Canonical form of a regrowth relative to the labelled T' (edges individually coloured) and the
rows of H(M0) (core G'-edges coloured by the row of their H'-edge): its isomorphisms are exactly the
isomorphisms of regrowths inducing the identity on E(T0) and E(H).
"""
function relative_digest(ch::Chamber)
    Gp = ch.Gp
    erow = zeros(Int, Gp.nEG)
    for (i, h) in enumerate(Gp.hedges), e in h.path
        erow[e] = ch.amap[i]
    end
    return morphism_digest(ch.Tp, Gp; reduced=false, tcol=1:ch.Tp.ne, gcol=erow)
end

"""Result of deforming one edge of a full-dimensional morphism."""
mutable struct EdgeResult
    status::Symbol                    # :drop (genus drops), :skip (wall seen before), :ok
    valw::Int
    wall::Union{Wall,Nothing}
    wall_digest::UInt128
    chambers::Vector{Chamber}         # all FD regrowths found
    uniq::Vector{Chamber}             # the multiset of adjacent chambers
    ncand::Int
    self_found::Int
    balanced::Bool
    balance_detail::String
    anomalies::Vector{String}
end

"""
    wall_balance(kind, chambers) -> (ok, detail)

T walls: Σ sign · |Mult| = 0. N walls: all |Mult| equal and the three resolution types occur
equally often (and at least once).
"""
function wall_balance(kind::Symbol, chs::Vector{Chamber})
    if kind == :T
        s = sum((c.sign * c.mult for c in chs); init=Int128(0))
        return s == 0, "sum $s"
    elseif kind == :N
        mults = Set(c.mult for c in chs)
        tc = [count(c -> c.ctype == j, chs) for j in 1:3]
        ok = length(mults) == 1 && tc[1] == tc[2] == tc[3] && tc[1] > 0
        return ok, "mults $(sort(collect(mults))) types $tc"
    end
    return false, "unexpected wall"
end

"""
    seen_before!(cache, h) -> Bool

Wall de-duplication: true if the wall digest `h` was seen before, otherwise records it.
`cache` is `nothing` (no de-duplication), a `Set{UInt128}` or a lossy `WallCache`.
"""
seen_before!(::Nothing, h::UInt128) = false
seen_before!(s::Set{UInt128}, h::UInt128) = h in s ? true : (push!(s, h); false)

"""
    deform_edge(E, M, t1, self_digest; seen_walls=nothing) -> EdgeResult

The deformation step for the edge `t1` of the full-dimensional `M` (whose canonical digest is
`self_digest`). If the wall's digest was seen before according to `seen_walls` (see
[`seen_before!`](@ref)), the wall is skipped (status `:skip`). With `want_digest`, only chambers
`ch` with `want_digest(ch)` get their canonical digest (the others keep digest 0).
"""
function deform_edge(E::EngineA, M::GluingDatum, t1::Int, self_digest::UInt128; seen_walls=nothing,
    want_digest::Union{Nothing,Function}=nothing)
    g, PT = E.g, E.PT
    res = EdgeResult(:ok, 0, nothing, UInt128(0), Chamber[], Chamber[], 0, 0, false, "", String[])
    M0, iw = limit(M, t1)
    if genus(M0, PT) < g
        res.status = :drop
        res.valw = length(incidence(M0)[iw])
        return res
    end
    W = wall_stage1(M0, iw, PT)
    res.wall = W
    res.valw = W.valw
    res.wall_digest = morphism_digest(M0, W.G0; reduced=E.reduced)
    if seen_before!(seen_walls, res.wall_digest)
        res.status = :skip
        return res
    end
    wall_stage2!(E, W)
    W.kind == :X && push!(res.anomalies, "unexpected wall type: |E(H0)| = $(W.R0), |V(H0)| = $(length(W.G0.hv))")
    G0 = W.G0
    for (S, Sp) in splits(W.valw)
        lu = length(S) + 1
        items = AItems[]
        optlists = Vector{LocalOpt}[]
        ok = true
        for A in W.A_list
            it = a_items(W, A, S, Sp)
            push!(items, it)
            if E.dng && any(e -> !G0.alive_e[e] && G0.em[e] != 1, G0.adj[A])
                push!(res.anomalies, "limit violates dangling-no-glue")
                ok = false
            end
            opts = E.paths ? local_options_paths(E.memo, G0.vm[A], it.usig, it.vsig, E.dng) :
                   local_options(E.memo, G0.vm[A], it.usig, it.vsig, E.dng)
            if isempty(opts)
                ok = false
                break
            end
            push!(optlists, opts)
        end
        ok || continue
        for combo in gen_combos(optlists, E.prune_cm ? 3 - lu : nothing)
            res.ncand += 1
            Tp, Gp, att = build_regrown(W, S, items, [optlists[i][c] for (i, c) in enumerate(combo)])
            ch = eval_candidate(E, W, S, Tp, Gp, att)
            ch === nothing || push!(res.chambers, ch)
        end
    end
    for ch in res.chambers
        # with a filter, chambers that fail it keep digest 0 (e.g. other H types in a shard worker)
        if want_digest !== nothing && !want_digest(ch)
            continue
        end
        ch.digest = morphism_digest(ch.Tp, ch.Gp; reduced=E.reduced)
        ch.digest == self_digest && (res.self_found += 1)
        isempty(ch.anomaly) || push!(res.anomalies, "chamber anomaly: " * join(ch.anomaly, "; "))
    end
    res.self_found >= 1 || push!(res.anomalies, "the original morphism was not regrown")
    groups = Dict{Tuple{Vector{Int},Int,Vector{Int}},Vector{Chamber}}()
    for ch in res.chambers
        push!(get!(groups, (ch.S, ch.ctype, ch.newcol), Chamber[]), ch)
    end
    for lst in values(groups)
        if length(lst) == 1
            push!(res.uniq, lst[1])
            continue
        end
        sub = Dict{UInt128,Chamber}()
        for c in lst
            c.relcert = relative_digest(c)
            haskey(sub, c.relcert) || (sub[c.relcert] = c)
        end
        if length(sub) > 1
            _count!(E, :same_cone_distinct_chambers)
            push!(res.anomalies, "same cone (split, type, column) realised by $(length(sub)) relatively non-isomorphic regrowths")
        end
        append!(res.uniq, values(sub))
    end
    res.balanced, res.balance_detail = wall_balance(W.kind, res.uniq)
    return res
end
