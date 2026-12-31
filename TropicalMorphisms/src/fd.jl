# Full-dimensional DT-morphisms: analysis of a gluing datum and the published FD properties.

"""
    FDInfo

Analysis of a full-dimensional gluing datum: H trivalent of genus g and det A ≠ 0.
`B` is the row-scaled edge-length matrix (rows = `G.hedges`, columns = edges of T) with row
scalings `ds`; `detB = D · det A`; `mult = detB / 2^lT` (signed: the sign depends on the row and
column orders).
"""
struct FDInfo
    G::GGraph
    B::Matrix{Int}
    ds::Vector{Int}
    detB::Int128
    lT::Int
    mult::Int128
end

"""
    fd_analyze(M, g; G=analyze_graph(M)) -> Union{FDInfo, Nothing}

`FDInfo` if `M` is full-dimensional of genus `g` (H trivalent of genus g and det A ≠ 0), else
`nothing`. Throws if 2^{l(T)} does not divide det B (that would contradict Part I).
"""
function fd_analyze(M::GluingDatum, g::Integer; G::GGraph=analyze_graph(M))
    is_trivalent_H(G, g) || return nothing
    L = lcm_upto(M.d)
    B, ds = scale_rows(row_numerators(G, M, L), L)
    detB = exact_det(B)
    detB == 0 && return nothing
    lT = nleaves(M)
    q, r = divrem(detB, Int128(1) << lT)
    r == 0 || error("2^l(T) does not divide det B for $M")
    return FDInfo(G, B, ds, detB, lT, q)
end

"""Product of the row scalings, D."""
function row_scaling(info::FDInfo)
    D = Int128(1)
    for d in info.ds
        D, o = Base.Checked.mul_with_overflow(D, Int128(d))
        o && return prod(BigInt, info.ds; init=big(1))
    end
    return D
end

"""
    fd_property_violations(M, info) -> Vector{String}

Checks the consequences of full-dimensionality proved in Parts I/II: change-minimal, local
Riemann–Hurwitz, dangling-no-glue, no-return, pass-once, the edge-denominator lemma, valency ≤ 3,
integral multiplicity. Returns the violations (empty for every FD morphism).
"""
function fd_property_violations(M::GluingDatum, info::FDInfo)
    G = info.G
    viol = String[]
    inc = incidence(M)
    r = r_values(G)
    ch = zeros(Int, M.nv)
    for x in 1:G.nvG
        ch[G.vt[x]] += r[x]
    end
    for v in 1:M.nv
        ch[v] + length(inc[v]) == 3 || push!(viol, "change-minimal at vertex $v")
        length(inc[v]) <= 3 || push!(viol, "valency > 3 at vertex $v")
    end
    any(<(0), r) && push!(viol, "negative local Riemann-Hurwitz number")
    for x in 1:G.nvG
        !G.alive_v[x] && G.vm[x] != 1 && push!(viol, "dangling-no-glue (vertex)")
    end
    for e in 1:G.nEG
        !G.alive_e[e] && G.em[e] != 1 && push!(viol, "dangling-no-glue (edge)")
    end
    for x in 1:G.nvG
        if G.alive_v[x] && length(inc[G.vt[x]]) != 1
            ts = Set(G.et[e] for e in G.adj[x] if G.alive_e[e])
            length(ts) < 2 && push!(viol, "no-return")
        end
    end
    leafedge = [length(inc[a]) == 1 || length(inc[b]) == 1 for (a, b) in M.ends]
    for (i, h) in enumerate(G.hedges)
        seen = Set{Int}()
        for e in h.path
            t = G.et[e]
            leafedge[t] && continue
            if t in seen
                push!(viol, "pass-once")
                break
            end
            push!(seen, t)
        end
        ms = [G.em[e] for e in h.path]
        di = info.ds[i]
        if any(leafedge[G.et[e]] for e in h.path)
            (di == 1 && all(==(1), ms)) || push!(viol, "edge denominators (a)")
        else
            vals = unique(ms)
            if length(vals) == 1
                di == vals[1] || push!(viol, "edge denominators (b)")
            elseif length(vals) == 2
                k = minimum(vals)
                (maximum(vals) == k + 1 && di == k * (k + 1)) || push!(viol, "edge denominators (c)")
            else
                push!(viol, "edge denominators (> 2 indices)")
            end
        end
    end
    return viol
end

# ---------------------------------------------------------------------------------------------
# features used by the fibre predicates

"""
    tripod_blocks(M, info) -> Int

Number of generalized tripod blocks: trivalent vertices w of T with three H-edges whose
rows are (t_i + t_j)/k1, (t_i + t_k)/k2, (t_j + t_k)/k3 for the three edges t_i, t_j, t_k at w.
Each block contributes a factor 2 to |Mult| (observed at g = 4, 6, 8).
"""
function tripod_blocks(M::GluingDatum, info::FDInfo)
    inc = incidence(M)
    B = info.B
    nblocks = 0
    for v in 1:M.nv
        length(inc[v]) == 3 || continue
        ti, tj, tk = inc[v]
        found = 0
        for pair in ((ti, tj), (ti, tk), (tj, tk))
            for i in axes(B, 1)
                supp = findall(!=(0), view(B, i, :))
                if length(supp) == 2 && Set(supp) == Set(pair) && B[i, pair[1]] == B[i, pair[2]]
                    found += 1
                    break
                end
            end
        end
        found == 3 && (nblocks += 1)
    end
    return nblocks
end

"""
    cycle_dilation(M, info) -> (dilated, on_cycle)

For every edge of H: whether it contains a G-edge of index ≥ 2, and whether it lies on a cycle
of H (is not a bridge). The relaxed fibre predicate asks for an edge with both.
"""
function cycle_dilation(M::GluingDatum, info::FDInfo)
    G = info.G
    nH, edges = H_edge_list(G)
    bridge = H_bridges(nH, edges)
    dilated = [any(G.em[e] >= 2 for e in h.path) for h in G.hedges]
    return dilated, .!bridge
end

has_cycle_dilation(M::GluingDatum, info::FDInfo) = any(.&(cycle_dilation(M, info)...))
