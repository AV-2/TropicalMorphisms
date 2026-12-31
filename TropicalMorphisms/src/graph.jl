# The graph G = G(M) of a gluing datum, its 2-core and the graph H(M).
#
# G has a vertex (v, B) for every vertex v of T and block B of pv[v], and an edge (t, B) for every
# edge t = (a, b) of T and block B of pe[t]; it joins the blocks of pv[a] and pv[b] containing B.
# The index of a vertex or edge is m = |B|. G may have parallel edges but no loops.
# Dangling = not in the 2-core. H(M) has as vertices the 2-core vertices of core-degree ≥ 3 and as
# edges the maximal 2-core paths through core-degree-2 vertices.

"""An edge of H: endpoints `x`, `y` (G-vertices) and the path of G-edges from `x` to `y`."""
struct HEdge
    x::Int
    y::Int
    path::Vector{Int}
end

"""
    GGraph

The graph G(M). G-vertices over the T-vertex `v` are `voff[v] + b` for the blocks `b` of `pv[v]`;
G-edges over the T-edge `t` are `eoff[t] + b` for the blocks `b` of `pe[t]`. After
[`compute_core!`](@ref) and [`compute_H!`](@ref) the core and H fields are filled.
"""
mutable struct GGraph
    nvG::Int
    nEG::Int
    voff::Vector{Int}
    eoff::Vector{Int}
    vm::Vector{Int}        # index of each G-vertex
    vt::Vector{Int}        # T-vertex under each G-vertex
    ex::Vector{Int}        # G-edge e joins ex[e] (over the first end of T-edge et[e]) ...
    ey::Vector{Int}        # ... and ey[e] (over the second end)
    et::Vector{Int}        # T-edge under each G-edge
    em::Vector{Int}        # index of each G-edge
    emk::Vector{UInt16}    # sheets of each G-edge
    adj::Vector{Vector{Int}}
    alive_v::Vector{Bool}  # in the 2-core
    alive_e::Vector{Bool}
    cd::Vector{Int}        # core degree
    hv::Vector{Int}        # vertices of H
    hedges::Vector{HEdge}  # edges of H
end

"""
    build_graph(M, PT) -> GGraph

Vertices, edges and adjacency of G(M) (without the 2-core; see [`analyze_graph`](@ref)).
"""
function build_graph(M::GluingDatum, PT::PartTable=parttable(M.d))
    voff = zeros(Int, M.nv)
    vm = Int[]
    vt = Int[]
    n = 0
    for v in 1:M.nv
        voff[v] = n
        p = M.pv[v]
        n += nblocks(PT, p)
        append!(vm, block_sizes(PT, p))
        append!(vt, Iterators.repeated(v, nblocks(PT, p)))
    end
    ex = Int[]
    ey = Int[]
    et = Int[]
    em = Int[]
    emk = UInt16[]
    eoff = zeros(Int, M.ne)
    for t in 1:M.ne
        a, b = M.ends[t]
        ra, rb = rgs(PT, M.pv[a]), rgs(PT, M.pv[b])
        eoff[t] = length(ex)
        for mk in block_masks(PT, M.pe[t])
            s = trailing_zeros(mk) + 1
            push!(ex, voff[a] + ra[s])
            push!(ey, voff[b] + rb[s])
            push!(et, t)
            push!(em, count_ones(mk))
            push!(emk, mk)
        end
    end
    nE = length(ex)
    adj = [Int[] for _ in 1:n]
    for e in 1:nE
        push!(adj[ex[e]], e)
        push!(adj[ey[e]], e)
    end
    return GGraph(n, nE, voff, eoff, vm, vt, ex, ey, et, em, emk, adj,
        Bool[], Bool[], Int[], Int[], HEdge[])
end

@inline other_end(G::GGraph, e::Int, x::Int) = G.ex[e] == x ? G.ey[e] : G.ex[e]

function is_connected(G::GGraph)
    G.nvG == 0 && return true
    seen = falses(G.nvG)
    seen[1] = true
    stack = [1]
    while !isempty(stack)
        x = pop!(stack)
        for e in G.adj[x]
            y = other_end(G, e, x)
            seen[y] || (seen[y] = true; push!(stack, y))
        end
    end
    return all(seen)
end

"""
    r_values(G) -> Vector{Int}

Local Riemann–Hurwitz numbers r(A) = 2(m(A) - 1) - Σ_{e ∋ A} (m(e) - 1) of the G-vertices.
"""
function r_values(G::GGraph)
    r = [2 * (m - 1) for m in G.vm]
    for e in 1:G.nEG
        c = G.em[e] - 1
        if c != 0
            r[G.ex[e]] -= c
            r[G.ey[e]] -= c
        end
    end
    return r
end

"""
    compute_core!(G)

The 2-core of G by peeling leaves; fills `alive_v`, `alive_e` and the core degrees `cd`.
"""
function compute_core!(G::GGraph)
    n, nE = G.nvG, G.nEG
    deg = [length(a) for a in G.adj]
    alive_v = fill(true, n)
    alive_e = fill(true, nE)
    stack = [x for x in 1:n if deg[x] <= 1]
    while !isempty(stack)
        x = pop!(stack)
        alive_v[x] || continue
        alive_v[x] = false
        for e in G.adj[x]
            if alive_e[e]
                alive_e[e] = false
                y = other_end(G, e, x)
                deg[y] -= 1
                deg[x] -= 1
                deg[y] == 1 && push!(stack, y)
            end
        end
    end
    G.alive_v = alive_v
    G.alive_e = alive_e
    G.cd = deg
    return G
end

"""
    compute_H!(G)

Vertices (core degree ≥ 3) and edges (maximal core paths) of H. Requires [`compute_core!`](@ref).
"""
function compute_H!(G::GGraph)
    hv = [x for x in 1:G.nvG if G.alive_v[x] && G.cd[x] >= 3]
    isH = falses(G.nvG)
    isH[hv] .= true
    used = falses(G.nEG)
    hedges = HEdge[]
    for x in hv
        for e in G.adj[x]
            (G.alive_e[e] && !used[e]) || continue
            path = [e]
            used[e] = true
            cur = other_end(G, e, x)
            prev = e
            while !isH[cur]
                e2 = 0
                for e3 in G.adj[cur]
                    if G.alive_e[e3] && e3 != prev
                        e2 = e3
                        break
                    end
                end
                push!(path, e2)
                used[e2] = true
                prev = e2
                cur = other_end(G, e2, cur)
            end
            push!(hedges, HEdge(x, cur, path))
        end
    end
    G.hv = hv
    G.hedges = hedges
    return G
end

"""
    analyze_graph(M, PT) -> GGraph

G(M) with its 2-core and H(M).
"""
analyze_graph(M::GluingDatum, PT::PartTable=parttable(M.d)) = compute_H!(compute_core!(build_graph(M, PT)))

"""
    is_trivalent_H(G, g)

True if H(M) is trivalent of genus `g` (2g - 2 vertices, 3g - 3 edges).
"""
function is_trivalent_H(G::GGraph, g::Integer)
    length(G.hedges) == 3g - 3 || return false
    length(G.hv) == 2g - 2 || return false
    return all(x -> G.cd[x] == 3, G.hv)
end

"""
    H_edge_list(G) -> (nH, edges)

H as an abstract multigraph on `1:nH` (loops allowed), edges in the order of `G.hedges`.
"""
function H_edge_list(G::GGraph)
    idx = Dict(x => i for (i, x) in enumerate(G.hv))
    return length(G.hv), [(idx[h.x], idx[h.y]) for h in G.hedges]
end

"""
    H_bridges(nH, edges) -> Vector{Bool}

Which edges of a multigraph are bridges (loops and parallel edges are never bridges).
"""
function H_bridges(nH::Int, edges::Vector{Tuple{Int,Int}})
    # an edge is a bridge iff removing it disconnects its ends
    isbridge = falses(length(edges))
    for (i, (a, b)) in enumerate(edges)
        a == b && continue
        seen = falses(nH)
        seen[a] = true
        stack = [a]
        while !isempty(stack)
            x = pop!(stack)
            for (j, (u, v)) in enumerate(edges)
                j == i && continue
                if u == x && !seen[v]
                    seen[v] = true
                    push!(stack, v)
                elseif v == x && !seen[u]
                    seen[u] = true
                    push!(stack, u)
                end
            end
        end
        isbridge[i] = !seen[b]
    end
    return collect(isbridge)
end
