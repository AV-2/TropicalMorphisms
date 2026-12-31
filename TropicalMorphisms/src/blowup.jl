# Sheet-free regrowth of a vertex of the tree at a codimension-one limit (engine A, part 1).
#
# Why sheet-free: regrowing w0 → t1' = {u', v'} by choosing new partitions of a FIXED literal gluing
# datum M0 misses regrowths that need the sheets of a branch at w0 to be relabelled (a "branch swap";
# at g = 4 the literal enumeration reaches only 130 of the 144 classes). So we regrow at the level of
# the DT-morphism G0 → T0: every vertex A of G0 above w0 is replaced by a tree Θ_A — bipartite, with
# "bins" above u' and above v' (the new G-vertices) and weighted edges above t1' — and every G0-edge
# at A is re-attached to a bin on its side. Harmonicity: at every bin C and every T'-edge at its
# T'-vertex, the indices of the G'-edges at C above that T'-edge sum to m(C).
# Non-dangling edges ("items") are labelled; dangling edges are interchangeable fillers of index 1
# (dangling-no-glue holds for limits of FD morphisms).

# ---------------------------------------------------------------------------------------------
# weighted bipartite trees Θ with margins m on each side

"""
    Theta

A weighted bipartite tree: bins `1:nU` (above u') with margins `muU`, bins `1:nV` (above v') with
margins `muV`, edges `(iu, iv, w)`. `adj` is on the combined bins `1:nU+nV` (V bin `iv` is
`nU + iv`). `baseU/baseV` are the local Riemann–Hurwitz numbers before items are attached;
`auts` are the automorphisms as pairs of bin permutations.
"""
struct Theta
    muU::Vector{Int}
    muV::Vector{Int}
    edges::Vector{NTuple{3,Int}}
    nU::Int
    nV::Int
    adj::Vector{Vector{Int}}
    baseU::Vector{Int}
    baseV::Vector{Int}
    auts::Vector{Tuple{Vector{Int},Vector{Int}}}
    allones::Bool
end

const _PERMS = Dict{Int,Vector{Vector{Int}}}()

"""All permutations of `1:n` (cached)."""
function permutations_of(n::Int)
    get!(_PERMS, n) do
        out = Vector{Vector{Int}}()
        p = collect(1:n)
        function rec(k)
            if k > n
                push!(out, copy(p))
                return
            end
            for i in k:n
                p[k], p[i] = p[i], p[k]
                rec(k + 1)
                p[k], p[i] = p[i], p[k]
            end
        end
        rec(1)
        sort!(out)
    end
end

function _canon_theta(muU, muV, edges)
    nU, nV = length(muU), length(muV)
    best = nothing
    for pu in permutations_of(nU)          # pu[old] = new
        mu_ = muU[invperm(pu)]
        for pv in permutations_of(nV)
            mv_ = muV[invperm(pv)]
            es = sort!([(pu[iu], pv[iv], w) for (iu, iv, w) in edges])
            key = (mu_, mv_, es)
            if best === nothing || isless(key, best)
                best = key
            end
        end
    end
    return best
end

const _THETAS = Dict{Int,Vector{Theta}}()

"""
    thetas(m) -> Vector{Theta}

All weighted bipartite trees with margins summing to `m` on each side, up to relabelling of
bins. They correspond to pairs of partitions (pu, pv) of `1:m` with join = one block and
#blocks(meet) = #blocks(pu) + #blocks(pv) - 1.
"""
function thetas(m::Int)
    get!(_THETAS, m) do
        PT = parttable(m)
        seen = Set{Any}()
        out = Theta[]
        for pu in 1:PT.n, pv in 1:PT.n
            PT.join[pu, pv] == PT.single || continue
            pt = PT.meet[pu, pv]
            PT.nb[pt] == PT.nb[pu] + PT.nb[pv] - 1 || continue
            edges = [(Int(PT.rgs[pu][trailing_zeros(mk)+1]), Int(PT.rgs[pv][trailing_zeros(mk)+1]), count_ones(mk))
                     for mk in PT.masks[pt]]
            key = _canon_theta(PT.sizes[pu], PT.sizes[pv], edges)
            key in seen && continue
            push!(seen, key)
            muU, muV, es = key
            nU, nV = length(muU), length(muV)
            adj = [Int[] for _ in 1:nU+nV]
            fsU = zeros(Int, nU)
            fsV = zeros(Int, nV)
            for (iu, iv, w) in es
                push!(adj[iu], nU + iv)
                push!(adj[nU+iv], iu)
                fsU[iu] += w - 1
                fsV[iv] += w - 1
            end
            baseU = [2 * (muU[i] - 1) - fsU[i] for i in 1:nU]
            baseV = [2 * (muV[i] - 1) - fsV[i] for i in 1:nV]
            eset = sort(es)
            auts = Tuple{Vector{Int},Vector{Int}}[]
            for qu in permutations_of(nU)
                all(muU[qu[i]] == muU[i] for i in 1:nU) || continue
                for qv in permutations_of(nV)
                    all(muV[qv[i]] == muV[i] for i in 1:nV) || continue
                    if sort!([(qu[iu], qv[iv], w) for (iu, iv, w) in es]) == eset
                        push!(auts, (qu, qv))
                    end
                end
            end
            push!(out, Theta(muU, muV, es, nU, nV, adj, baseU, baseV, auts, all(==(1), muU) && all(==(1), muV)))
        end
        out
    end
end

# ---------------------------------------------------------------------------------------------
# local options for one vertex A of G0 above w0

"""One admissible blow-up of a vertex A: a Θ and an assignment of A's non-dangling items to bins."""
struct LocalOpt
    theta::Theta
    uassign::Vector{Int}    # bin (1:nU) of each non-dangling item on the u' side, flattened by position
    vassign::Vector{Int}    # bin (1:nV) of each item on the v' side
    rU::Int                 # Σ of the local RH numbers of the bins above u'
    rV::Int
    alive::Vector{Bool}     # bins in the Steiner tree of the item-carrying bins (non-dangling)
end

# Assignments of the items of one side to bins: for every position (T-edge), the item sizes at a bin
# sum to at most its margin. Returns (flat assignment, r-values per bin, item count per bin).
function _side_assign(mu::Vector{Int}, base::Vector{Int}, sig::Vector{Vector{Int}})
    nb = length(mu)
    per_pos = Vector{Vector{Vector{Int}}}()
    for sizes in sig
        opts = Vector{Vector{Int}}()
        k = length(sizes)
        cap = copy(mu)
        cur = Int[]
        function rec(j)
            if j > k
                push!(opts, copy(cur))
                return
            end
            s = sizes[j]
            for b in 1:nb
                if cap[b] >= s
                    cap[b] -= s
                    push!(cur, b)
                    rec(j + 1)
                    pop!(cur)
                    cap[b] += s
                end
            end
        end
        rec(1)
        push!(per_pos, opts)
    end
    flat_sizes = reduce(vcat, sig; init=Int[])
    res = Tuple{Vector{Int},Vector{Int},Vector{Int}}[]
    for combo in Iterators.product(per_pos...)
        flat = reduce(vcat, combo; init=Int[])
        r = copy(base)
        cnt = zeros(Int, nb)
        for (j, b) in enumerate(flat)
            r[b] -= flat_sizes[j] - 1
            cnt[b] += 1
        end
        minimum(r) < 0 && continue
        push!(res, (flat, r, cnt))
    end
    return res
end

const LocalMemoKey = Tuple{Int,Vector{Vector{Int}},Vector{Vector{Int}},Bool}

"""
    local_options(memo, mA, usig, vsig, dng) -> Vector{LocalOpt}

All admissible blow-ups of a vertex of index `mA` whose non-dangling items have sizes `usig[i]`
at the i-th position attached to u' (and `vsig` for v'). Options satisfy local RH at every bin;
every non-dangling bin has non-dangling degree 2 or 3 (so H stays trivalent); with `dng`,
dangling bins and edges have index 1. Options are taken up to automorphisms of Θ.
"""
function local_options(memo::Dict{LocalMemoKey,Vector{LocalOpt}}, mA::Int,
    usig::Vector{Vector{Int}}, vsig::Vector{Vector{Int}}, dng::Bool)
    key = (mA, usig, vsig, dng)
    haskey(memo, key) && return memo[key]
    nitems = sum(length, usig; init=0) + sum(length, vsig; init=0)
    out = LocalOpt[]
    seen = Set{Tuple{Int,Vector{Int},Vector{Int}}}()
    for (ti, th) in enumerate(thetas(mA))
        nU, nV = th.nU, th.nV
        nbins = nU + nV
        nitems == 0 && dng && !th.allones && continue
        Uopts = _side_assign(th.muU, th.baseU, usig)
        isempty(Uopts) && continue
        Vopts = _side_assign(th.muV, th.baseV, vsig)
        isempty(Vopts) && continue
        mus = vcat(th.muU, th.muV)
        for (ua, ur, ucnt) in Uopts, (va, vr, vcnt) in Vopts
            cnt = vcat(ucnt, vcnt)
            alive = fill(false, nbins)
            if nitems > 0
                # Steiner subtree of the bins carrying non-dangling items
                deg = [length(a) for a in th.adj]
                fill!(alive, true)
                stack = [x for x in 1:nbins if deg[x] <= 1 && cnt[x] == 0]
                while !isempty(stack)
                    x = pop!(stack)
                    alive[x] || continue
                    alive[x] = false
                    for y in th.adj[x]
                        if alive[y]
                            deg[y] -= 1
                            deg[y] <= 1 && cnt[y] == 0 && push!(stack, y)
                        end
                    end
                end
                ok = true
                for x in 1:nbins
                    if alive[x]
                        ndd = cnt[x] + count(y -> alive[y], th.adj[x])
                        if ndd < 2 || ndd > 3
                            ok = false
                            break
                        end
                    end
                end
                ok || continue
                if dng
                    any(x -> !alive[x] && mus[x] != 1, 1:nbins) && continue
                    any(((iu, iv, w),) -> w != 1 && !(alive[iu] && alive[nU+iv]), th.edges) && continue
                end
            end
            # canonical representative under the automorphisms of Θ
            best = (ua, va)
            for (qu, qv) in th.auts
                cand = ([qu[b] for b in ua], [qv[b] for b in va])
                isless(cand, best) && (best = cand)
            end
            k2 = (ti, best[1], best[2])
            k2 in seen && continue
            push!(seen, k2)
            push!(out, LocalOpt(th, ua, va, sum(ur), sum(vr), alive))
        end
    end
    memo[key] = out
    return out
end

# ---------------------------------------------------------------------------------------------
# DT-morphism → gluing datum

"""
    dtm_to_gluing(T, G, d) -> GluingDatum

A gluing datum of the DT-morphism G → T (G given by `vt, vm, ex, ey, et, em`): sheets are assigned
from the fibre over vertex 1 of T and pushed along T, splitting each G-vertex's sheet set among its
edges above each T-edge.
"""
function dtm_to_gluing(T::Tree, G::GGraph, d::Int)
    PT = parttable(d)
    vcls = [Int[] for _ in 1:T.nv]
    for x in 1:G.nvG
        push!(vcls[G.vt[x]], x)
    end
    ecls = [Int[] for _ in 1:T.ne]
    for e in 1:G.nEG
        push!(ecls[G.et[e]], e)
    end
    chiV = zeros(UInt16, G.nvG)
    chiE = zeros(UInt16, G.nEG)
    nxt = 0
    for x in vcls[1]
        chiV[x] = ((UInt16(1) << G.vm[x]) - UInt16(1)) << nxt
        nxt += G.vm[x]
    end
    nxt == d || error("fibre over the root does not have degree d")
    inc = [Int[] for _ in 1:T.nv]
    for (t, (a, b)) in enumerate(T.ends)
        push!(inc[a], t)
        push!(inc[b], t)
    end
    visited = falses(T.nv)
    visited[1] = true
    stack = [1]
    while !isempty(stack)
        x = pop!(stack)
        for t in inc[x]
            a, b = T.ends[t]
            y = a == x ? b : a
            visited[y] && continue
            visited[y] = true
            for X in vcls[x]
                avail = chiV[X]
                for e in G.adj[X]
                    G.et[e] == t || continue
                    take = UInt16(0)
                    for _ in 1:G.em[e]
                        low = avail & (~avail + UInt16(1))
                        take |= low
                        avail ⊻= low
                    end
                    chiE[e] = take
                end
                avail == 0 || error("balancing violated")
            end
            for Y in vcls[y]
                chiV[Y] = 0
            end
            for e in ecls[t]
                Y = G.vt[G.ex[e]] == y ? G.ex[e] : G.ey[e]
                chiV[Y] |= chiE[e]
            end
            for Y in vcls[y]
                count_ones(chiV[Y]) == G.vm[Y] || error("vertex index mismatch")
            end
            push!(stack, y)
        end
    end
    lab = zeros(Int, d)
    function part(cls, chi)
        fill!(lab, 0)
        for (k, X) in enumerate(cls), s in 1:d
            (chi[X] >> (s - 1)) & 1 == 1 && (lab[s] = k)
        end
        any(==(0), lab) && error("sheet not covered")
        return partition_index(PT, lab)
    end
    pv = [part(vcls[v], chiV) for v in 1:T.nv]
    pe = [part(ecls[t], chiE) for t in 1:T.ne]
    return GluingDatum(d, T.nv, T.ne, copy(T.ends), pv, pe)
end

"""
    graph_from_lists(vt, vm, ex, ey, et, em) -> GGraph

A G-graph given by explicit lists (no gluing datum), with adjacency built.
"""
function graph_from_lists(vt, vm, ex, ey, et, em)
    n, nE = length(vt), length(ex)
    adj = [Int[] for _ in 1:n]
    for e in 1:nE
        push!(adj[ex[e]], e)
        push!(adj[ey[e]], e)
    end
    return GGraph(n, nE, Int[], Int[], vm, vt, ex, ey, et, em, UInt16[], adj,
        Bool[], Bool[], Int[], Int[], HEdge[])
end

# ---------------------------------------------------------------------------------------------
# Direct generation of local options (any vertex index)
#
# Structure of an admissible blow-up with items (dangling-no-glue and change-minimality at u' and v'):
# the dead bins are unit leaves (index 1, one edge of weight 1) hanging off the alive bins; the alive
# bins form a tree C whose leaves carry items, with cnt + deg_C ∈ {2, 3}. The local Riemann–Hurwitz
# number of an alive bin is r = mu + ℓ + deg_C - 2 - Σ_items (size - 1), where ℓ is its number of
# unit leaves. Each side's total r is at most 3 - (valency of u' or v') ≤ 2, and an item-less bin of
# degree d_C ≥ 2 has r ≥ mu + d_C - 2 ≥ 2 d_C - 2, so there are no item-less bins of degree 3 and
# every bin of C has degree ≤ 2: C is a PATH. Its endpoints carry 1–2 items, interior bins 0–1 items
# (a single bin carries 2–3 items). Options are enumerated as paths up to reversal.

"""
    local_options_paths(memo, mA, usig, vsig, dng) -> Vector{LocalOpt}

Same contract as [`local_options`](@ref) (for `dng = true`), but generated directly as path cores
with unit leaves, and additionally pruned by change-minimality at v' (Σ r over the v' bins of one
vertex ≤ 3 - lv). Works for any index `mA`.
"""
function local_options_paths(memo::Dict{LocalMemoKey,Vector{LocalOpt}}, mA::Int,
    usig::Vector{Vector{Int}}, vsig::Vector{Vector{Int}}, dng::Bool)
    dng || error("local_options_paths requires dangling-no-glue")
    key = (mA, usig, vsig, dng)
    haskey(memo, key) && return memo[key]
    # items: (side, position, size); flattened in the order used by uassign / vassign
    items = Tuple{Int,Int,Int}[]
    for (p, sizes) in enumerate(usig), s in sizes
        push!(items, (1, p, s))
    end
    nUitems = length(items)
    for (p, sizes) in enumerate(vsig), s in sizes
        push!(items, (2, p, s))
    end
    nitems = length(items)
    budget = (3 - (length(usig) + 1), 3 - (length(vsig) + 1))
    out = LocalOpt[]
    if nitems == 0
        mA == 1 && push!(out, _option_from_path(1, [Int[]], Int[], [0], [1], items, nUitems, mA; unitstar=true))
        memo[key] = out
        return out
    end
    seen = Set{Any}()
    for k in 1:nitems+2, side1 in 1:2
        # a path with an even number of bins has one end on each side: start it on the u' side
        iseven(k) && side1 == 2 && continue
        sides = [isodd(i) ? side1 : 3 - side1 for i in 1:k]
        # every item goes to a bin of its side
        choices = [[b for b in 1:k if sides[b] == it[1]] for it in items]
        any(isempty, choices) && continue
        for assign in Iterators.product(choices...)
            cnt = zeros(Int, k)
            for b in assign
                cnt[b] += 1
            end
            ok = true
            for b in 1:k
                deg = k == 1 ? 0 : (b == 1 || b == k ? 1 : 2)
                if k == 1
                    ok &= 2 <= cnt[b] <= 3
                elseif deg == 1
                    ok &= 1 <= cnt[b] <= 2
                else
                    ok &= cnt[b] <= 1
                end
            end
            ok || continue
            binitems = [[i for i in 1:nitems if assign[i] == b] for b in 1:k]
            I = [sum((items[i][3] - 1 for i in binitems[b]); init=0) for b in 1:k]
            deg = [k == 1 ? 0 : (b == 1 || b == k ? 1 : 2) for b in 1:k]
            # bins: choose ℓ_b and mu_b along the path; w_b = mu_b - ℓ_b - w_{b-1}
            caps = [maximum((sum((items[i][3] for i in binitems[b] if items[i][2] == p && items[i][1] == sides[b]); init=0)
                             for p in 1:(sides[b] == 1 ? length(usig) : length(vsig))); init=0) for b in 1:k]
            ℓ = zeros(Int, k)
            mu = zeros(Int, k)
            w = zeros(Int, max(k - 1, 0))
            r = zeros(Int, k)
            function rec(b, wprev, rsum)
                if b > k
                    sum(w; init=0) + sum(ℓ) == mA || return
                    rep = (sides, [(sort(binitems[i]), ℓ[i]) for i in 1:k], copy(w))
                    if isodd(k) && k > 1
                        rev = (reverse(sides), [(sort(binitems[i]), ℓ[i]) for i in k:-1:1], reverse(w))
                        isless(rev, rep) && (rep = rev)
                    end
                    rep in seen && return
                    push!(seen, rep)
                    push!(out, _option_from_path(k, binitems, w, ℓ, sides, items, nUitems, mA))
                    return
                end
                s = sides[b]
                for lb in 0:mA, mub in max(caps[b], 1):mA
                    if k == 1
                        (lb == mub == mA) || continue
                        wb = 0
                    elseif b < k
                        wb = mub - lb - wprev
                        wb >= 1 || continue
                    else
                        mub == wprev + lb || continue
                        wb = 0
                    end
                    rb = mub + lb + deg[b] - 2 - I[b]
                    rb >= 0 || continue
                    rs = (s == 1 ? (rsum[1] + rb, rsum[2]) : (rsum[1], rsum[2] + rb))
                    (rs[1] <= budget[1] && rs[2] <= budget[2]) || continue
                    ℓ[b], mu[b], r[b] = lb, mub, rb
                    b < k && (w[b] = wb)
                    rec(b + 1, wb, rs)
                end
            end
            rec(1, 0, (0, 0))
        end
    end
    memo[key] = out
    return out
end

# Build the Theta (path core + unit leaves) and the LocalOpt of a path option.
function _option_from_path(k, binitems, w, ℓ, sides, items, nUitems, mA; unitstar::Bool=false)
    if unitstar
        th = Theta([1], [1], [(1, 1, 1)], 1, 1, [[2], [1]], [0], [0], Tuple{Vector{Int},Vector{Int}}[], true)
        return LocalOpt(th, Int[], Int[], 0, 0, [false, false])
    end
    # bin numbering: U side = core U bins in path order, then unit leaves of core V bins;
    #                V side = core V bins in path order, then unit leaves of core U bins
    uidx = Dict{Int,Int}()
    vidx = Dict{Int,Int}()
    muU = Int[]
    muV = Int[]
    for b in 1:k
        mub = (b > 1 ? w[b-1] : 0) + (b < k ? w[b] : 0) + ℓ[b]
        if sides[b] == 1
            push!(muU, mub); uidx[b] = length(muU)
        else
            push!(muV, mub); vidx[b] = length(muV)
        end
    end
    nUc, nVc = length(muU), length(muV)
    edges = NTuple{3,Int}[]
    for b in 1:k-1
        a, c = b, b + 1
        sides[a] == 1 ? push!(edges, (uidx[a], vidx[c], w[b])) : push!(edges, (uidx[c], vidx[a], w[b]))
    end
    for b in 1:k, _ in 1:ℓ[b]
        if sides[b] == 1
            push!(muV, 1); push!(edges, (uidx[b], length(muV), 1))
        else
            push!(muU, 1); push!(edges, (length(muU), vidx[b], 1))
        end
    end
    nU, nV = length(muU), length(muV)
    (sum(muU) == mA && sum(muV) == mA) || error("path option with wrong total weight")
    adj = [Int[] for _ in 1:nU+nV]
    fsU = zeros(Int, nU)
    fsV = zeros(Int, nV)
    for (iu, iv, wt) in edges
        push!(adj[iu], nU + iv); push!(adj[nU+iv], iu)
        fsU[iu] += wt - 1; fsV[iv] += wt - 1
    end
    baseU = [2 * (muU[i] - 1) - fsU[i] for i in 1:nU]
    baseV = [2 * (muV[i] - 1) - fsV[i] for i in 1:nV]
    th = Theta(muU, muV, edges, nU, nV, adj, baseU, baseV, Tuple{Vector{Int},Vector{Int}}[],
        all(==(1), muU) && all(==(1), muV))
    uassign = zeros(Int, nUitems)
    vassign = zeros(Int, length(items) - nUitems)
    for b in 1:k, i in binitems[b]
        if i <= nUitems
            uassign[i] = uidx[b]
        else
            vassign[i-nUitems] = vidx[b]
        end
    end
    # local RH sums (unit leaves have r = 0)
    rU = rV = 0
    for b in 1:k
        mub = sides[b] == 1 ? muU[uidx[b]] : muV[vidx[b]]
        degb = (b > 1) + (b < k)
        rb = mub + ℓ[b] + degb - 2 - sum((items[i][3] - 1 for i in binitems[b]); init=0)
        sides[b] == 1 ? (rU += rb) : (rV += rb)
    end
    alive = vcat([i <= nUc for i in 1:nU], [i <= nVc for i in 1:nV])
    return LocalOpt(th, uassign, vassign, rU, rV, alive)
end
