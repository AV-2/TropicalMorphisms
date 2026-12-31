# Exhaustive enumeration of FD_g by wall crossing (single process).
#
# Start from the caterpillar-of-loops seeds and apply the deformation step to every edge of every
# discovered full-dimensional morphism; new morphisms are deduplicated by canonical form. Part II:
# TM^d_g is connected through codimension one, so this reaches all of FD_g.

"""A discovered full-dimensional morphism."""
struct FDNode
    id::Int
    digest::UInt128
    datum::GluingDatum
    H::UInt128          # digest of H(M)
    mult::Int128        # |Mult|
    D::Integer
    lT::Int
    depth::Int
end

"""A distinct wall with its multiset of adjacent chambers."""
struct WallRecord
    digest::UInt128
    label::Tuple{Int,Symbol,Int,Int}
    ncones::Int
    balanced::Bool
    detail::String
end

"""Statistics and results of an enumeration."""
mutable struct Enumeration
    g::Int
    nodes::Vector{FDNode}
    index::Dict{UInt128,Int}
    walls::Vector{WallRecord}
    seen_walls::Set{UInt128}
    drops::Dict{Int,Int}            # genus-drop edges by valency of w0
    skipped::Int                    # wall instances skipped (seen before)
    unbalanced::Int
    anomalies::Vector{String}
    engine::EngineA
    processed::Int
end

function _add_node!(R::Enumeration, M::GluingDatum, digest::UInt128, depth::Int)
    info = fd_analyze(M, R.g)
    info === nothing && error("regrown morphism is not full-dimensional: $M")
    viol = fd_property_violations(M, info)
    isempty(viol) || push!(R.anomalies, "FD property violations $(viol) for $M")
    id = length(R.nodes) + 1
    push!(R.nodes, FDNode(id, digest, M, H_digest(info.G), abs(info.mult), row_scaling(info), info.lT, depth))
    R.index[digest] = id
    return id
end

"""
    enumerate_fd(g; maxnodes, verify=true, log_every=10_000) -> Enumeration

Breadth-first wall-crossing enumeration of FD_g from the caterpillar seeds. With `verify`, every
new morphism's gluing datum is re-analysed from scratch and its digest recomputed.
"""
function enumerate_fd(g::Int; maxnodes::Int=typemax(Int), maxprocessed::Int=typemax(Int), verify::Bool=true,
    log_every::Int=10_000, io::IO=stdout)
    E = EngineA(g)
    R = Enumeration(g, FDNode[], Dict{UInt128,Int}(), WallRecord[], Set{UInt128}(), Dict{Int,Int}(), 0, 0,
        String[], E, 0)
    for b in ballot_sequences(g)
        M = caterpillar_seed(g, b)
        dg = morphism_digest(M, analyze_graph(M))
        haskey(R.index, dg) || _add_node!(R, M, dg, 0)
    end
    t0 = time()
    head = 1
    while head <= length(R.nodes) && head <= maxprocessed
        node = R.nodes[head]
        head += 1
        R.processed += 1
        M = node.datum
        for t1 in 1:M.ne
            res = deform_edge(E, M, t1, node.digest; seen_walls=R.seen_walls)
            if res.status == :drop
                R.drops[res.valw] = get(R.drops, res.valw, 0) + 1
                continue
            elseif res.status == :skip
                R.skipped += 1
                continue
            end
            W = res.wall
            push!(R.walls, WallRecord(res.wall_digest, W.label, length(res.uniq), res.balanced, res.balance_detail))
            res.balanced || (R.unbalanced += 1)
            for a in res.anomalies
                push!(R.anomalies, "node $(node.id) edge $t1: $a")
            end
            for ch in res.chambers
                haskey(R.index, ch.digest) && continue
                length(R.nodes) >= maxnodes && continue
                Mn = dtm_to_gluing(ch.Tp, ch.Gp, E.d)
                if verify
                    dg2 = morphism_digest(Mn, analyze_graph(Mn))
                    dg2 == ch.digest || push!(R.anomalies, "digest of the regrown gluing datum differs: $Mn")
                end
                _add_node!(R, Mn, ch.digest, node.depth + 1)
            end
        end
        if log_every > 0 && (head - 1) % log_every == 0
            el = time() - t0
            println(io, "processed $(head-1) / found $(length(R.nodes)), walls $(length(R.walls)), ",
                "$(round((head-1)/el, digits=1)) nodes/s, unbalanced $(R.unbalanced), anomalies $(length(R.anomalies))")
            flush(io)
        end
    end
    return R
end

"""Summary statistics of an enumeration (counts by H type and multiplicity)."""
function enumeration_summary(R::Enumeration)
    htypes = Dict{UInt128,Int}()
    mults = Dict{Int128,Int}()
    for n in R.nodes
        htypes[n.H] = get(htypes, n.H, 0) + 1
        mults[n.mult] = get(mults, n.mult, 0) + 1
    end
    return (nodes=length(R.nodes), htypes=length(htypes), walls=length(R.walls),
        drops=sum(values(R.drops); init=0), unbalanced=R.unbalanced, anomalies=length(R.anomalies),
        mults=sort(collect(mults)))
end
