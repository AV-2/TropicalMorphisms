# Fibres of TM^d_g → M_g^trop and path lifting.
#
# A point of M_g^trop in the open cone C_H is given by a REFERENCE labelling of H (a concrete
# multigraph `edges` on 1:nH) and a vector y of positive edge lengths. A fibre point is a metric
# DT-morphism: a full-dimensional gluing datum M with positive T-edge lengths x such that the metric
# graph H(M) with lengths A·x is isometric to (H, y). We only use GENERIC points: all coordinates of
# y distinct, so the isometry is the unique length-preserving bijection of edges, found by matching
# values ("row matching"). Fibre points are identified up to isomorphism of metric morphisms by a
# metric digest (canonical form with T-edges labelled by their lengths).
#
# Path lifting: y moves along a straight segment y(s) = y0 + s·v, s ∈ [0, 1]; every fibre point moves
# linearly, x(s) = x + s·dx with A·dx = v (matched). When a coordinate x_t reaches 0 the point is on a
# wall; all chambers adjacent to the wall are computed (engine A) and the ones the path continues
# into (new coordinate increasing) replace the incoming ones. A segment may end on the face y_e = 0
# of C_H; the path then continues in the neighbouring cone C_H' obtained by a flip of e, and the
# fibre points continue into the chambers of the matching resolution type at the 4-valent walls.
# Invariant: Σ |Mult| over the fibre = C_{g/2} along the whole path (checked).

const QQ = Rational{BigInt}

const _LAST_GC = Ref(time())          # the last collection of either kind
const _LAST_FULL_GC = Ref(time())
const _GC_FILE = Ref("")              # control file of the policy (set_gc_control!); "" = the fixed policy
const _GC_POLICY = Ref((0.0, 2.0, Inf))
const _GC_READ = Ref(0.0)

"""
    set_gc_control!(path)

Let [`maybe_gc!`](@ref) follow the control file `path` (re-read every 30 s; the workers use
`<dir>/control/gc`). Its content, e.g. `young 5 full 60 rss 1.2`: a young-generation collection
(`GC.gc(false)`, cheap) every `young` seconds, a full one every `full` seconds, and a full one (at most every
10 s) when the process's resident memory exceeds `rss` GB. Without the file: a full collection every
`interval` seconds (forced full collections took 20–40 % of the workers' CPU time).
"""
set_gc_control!(path::AbstractString) = (_GC_FILE[] = String(path); _GC_READ[] = 0.0; nothing)

function _gc_policy(interval::Float64)
    f = _GC_FILE[]
    isempty(f) && return (0.0, interval, Inf)
    if time() - _GC_READ[] > 30
        _GC_READ[] = time()
        p = (0.0, interval, Inf)
        if isfile(f)
            try
                w = split(read(f, String))
                kv = Dict(w[i] => parse(Float64, w[i+1]) for i in 1:2:length(w)-1)
                p = (get(kv, "young", 0.0), get(kv, "full", interval), get(kv, "rss", Inf))
            catch
            end
        end
        _GC_POLICY[] = p
    end
    return _GC_POLICY[]
end

"""Resident memory of this process in GB (Linux; 0.0 elsewhere)."""
function _rss_gb()
    try
        return parse(Int, split(read("/proc/self/statm", String))[2]) * 4096 / 1e9
    catch
        return 0.0
    end
end

"""
    maybe_gc!(interval=2.0)

Garbage collection by policy (see [`set_gc_control!`](@ref)); by default a full collection if more than
`interval` seconds passed since the last one. Works around Julia 1.13's miscounting of BigInt memory (the
GC's live-bytes estimate grows without bound, after which automatic collections stop and real garbage
accumulates).
"""
function maybe_gc!(interval::Float64=2.0)
    young, full, rss = _gc_policy(interval)
    t = time()
    # a full collection at the interval, or over the memory threshold (at most every 10 s: resident memory
    # need not shrink after a collection, and a full one at every call would be the old cost again)
    if t - _LAST_FULL_GC[] > full || (rss < Inf && t - _LAST_FULL_GC[] > 10 && _rss_gb() > rss)
        GC.gc()
        _LAST_FULL_GC[] = t; _LAST_GC[] = t
    elseif young > 0 && t - _LAST_GC[] > young
        GC.gc(false)
        _LAST_GC[] = t
    end
    return nothing
end

catalan(n::Integer) = binomial(big(2n), big(n)) ÷ (n + 1)

"""Exact solution of the square system A x = b over the rationals (A invertible)."""
function rsolve(A::Matrix{QQ}, b::Vector{QQ})
    n = size(A, 1)
    M = hcat(copy(A), b)
    for k in 1:n
        piv = findfirst(i -> M[i, k] != 0, k:n)
        piv === nothing && error("singular matrix")
        piv += k - 1
        if piv != k
            M[k, :], M[piv, :] = M[piv, :], M[k, :]
        end
        p = M[k, k]
        for j in k:n+1
            M[k, j] //= p
        end
        for i in 1:n
            i == k && continue
            f = M[i, k]
            f == 0 && continue
            for j in k:n+1
                M[i, j] -= f * M[k, j]
            end
        end
    end
    return M[:, n+1]
end

"""Edge-length matrix A over QQ (rows = `G.hedges`, columns = edges of T)."""
function length_matrix(G::GGraph, ne::Int, d::Int)
    L = lcm_upto(d)
    return QQ.(row_numerators(G, ne, L)) .// L
end

struct NonGeneric <: Exception
    msg::String
end

"""
    match_rows(ℓ, y) -> Vector{Int}

The bijection rows → reference edges with ℓ[r] == y[perm[r]]; requires distinct values in y.
"""
function match_rows(ℓ::Vector{QQ}, y::Vector{QQ})
    idx = Dict{QQ,Int}()
    for (i, v) in enumerate(y)
        haskey(idx, v) && throw(NonGeneric("repeated edge length in y"))
        idx[v] = i
    end
    perm = [get(idx, v, 0) for v in ℓ]
    (any(==(0), perm) || length(unique(perm)) != length(perm)) && error("H-edge lengths do not match y")
    return perm
end

"""
    metric_digest(M, G, x[, dx]) -> UInt128

Digest of the metric morphism (M, x) up to isomorphism: canonical form of X(φ) (reduced) with each
T-edge labelled by the rank of its length, combined with the sorted list of lengths. With `dx`,
the digest of the GERM of a moving point: T-edges are labelled by (length, rate of change), so two
points at the same position that move apart are distinguished.
"""
function metric_digest(M::TreeLike, G::GGraph, x::Vector{QQ}, dx::Union{Vector{QQ},Nothing}=nothing)
    keys_ = dx === nothing ? [(v, zero(QQ)) for v in x] : collect(zip(x, dx))
    vals = sort(unique(keys_))
    rank = Dict(v => i for (i, v) in enumerate(vals))
    c = canonize(first(morphism_graph(M, G; reduced=true, tcol=[rank[k] for k in keys_]))).digest
    ctx = SHA.SHA2_256_CTX()
    SHA.update!(ctx, collect(reinterpret(UInt8, [c])))
    SHA.update!(ctx, Vector{UInt8}(join(("$(a):$(b)" for (a, b) in vals), ",")))
    return reinterpret(UInt128, SHA.digest!(ctx)[1:16])[1]
end

"""A fibre point being tracked along a segment (`metric`: germ key of (x - s·dx, dx), see `redirect!`)."""
mutable struct FibrePoint
    M::GluingDatum
    G::GGraph
    digest::UInt128          # combinatorial digest of X(φ)
    A::Matrix{QQ}
    mult::Int128             # |Mult|
    x::Vector{QQ}            # T-edge lengths at the current parameter
    dx::Vector{QQ}           # derivative along the current segment
    perm::Vector{Int}        # row r of A is reference edge perm[r]
    metric::UInt128
end

"""
    fibre_points(M, x, y, v, g, nH, edges) -> Vector{FibrePoint}

The germs of fibre points (M, x) over y moving in direction v: one for every isomorphism
H(M) → (reference H) that maps the lengths A·x to y. When y has distinct coordinates there is
exactly one; at a tie (some walls lie on hyperplanes y_a = y_b) there may be several, which move
apart along v.
"""
function fibre_points(M::GluingDatum, x::Vector{QQ}, y::Vector{QQ}, v::Vector{QQ}, g::Int,
    nH::Int, edges::Vector{Tuple{Int,Int}}; s::QQ=zero(QQ))
    G = analyze_graph(M)
    is_trivalent_H(G, g) || error("fibre point with non-trivalent H")
    A = length_matrix(G, M.ne, M.d)
    info = fd_analyze(M, g; G=G)
    info === nothing && error("fibre point is not full-dimensional")
    ℓ = A * x
    perms = if length(unique(y)) == length(y)
        [match_rows(ℓ, y)]
    else
        [β for β in edge_isomorphisms(G, nH, edges) if ℓ == y[β]]
    end
    isempty(perms) && error("H-edge lengths do not match y")
    dg = morphism_digest(M, G)
    out = FibrePoint[]
    for perm in perms
        dx = rsolve(A, v[perm])
        push!(out, FibrePoint(M, G, dg, A, abs(info.mult), x, dx, perm, metric_digest(M, G, x - s * dx, dx)))
    end
    return out
end

"""
Re-aim a point at a new direction v (same y), at the start (s = 0) of a segment. The point's key
`metric` is the germ digest of (x - s·dx, dx): it stays valid along the whole segment.
"""
function redirect!(p::FibrePoint, v::Vector{QQ})
    p.dx = rsolve(p.A, v[p.perm])
    p.metric = metric_digest(p.M, p.G, p.x, p.dx)
    return p
end

"""(time, edge) at which the point leaves its cone moving from parameter s, or (nothing, 0)."""
function exit_time(p::FibrePoint, s::QQ)
    best = nothing
    bt = 0
    tie = false
    for t in eachindex(p.x)
        p.dx[t] < 0 || continue
        τ = s + p.x[t] / (-p.dx[t])
        if best === nothing || τ < best
            best, bt, tie = τ, t, false
        elseif τ == best
            tie = true
        end
    end
    # simultaneous zeros are only a problem before the end of the segment (s < 1); at s = 1 the
    # target point may legitimately lie on a deeper face
    tie && best < 1 && throw(NonGeneric("two coordinates of one fibre point vanish together"))
    return best, bt
end

fibre_sum(pts) = sum((p.mult for p in pts); init=Int128(0))

"""Total |Mult| and number of distinct points of a fibre."""
fibre_summary(pts) = (sum=fibre_sum(pts), points=length(pts), mults=sort([p.mult for p in pts]))

# ---------------------------------------------------------------------------------------------
# reference graphs, automorphisms, flips

"""Edge permutations induced by automorphisms of a multigraph (the group P(H)), as a list."""
function edge_automorphisms(nH::Int, edges::Vector{Tuple{Int,Int}})
    X = multigraph(nH, edges)
    c = canonize(X; generators=true)
    nE = length(edges)
    gens = [[γ[nH+i] - nH for i in 1:nE] for γ in c.generators]
    id = collect(1:nE)
    group = Set([id])
    frontier = [id]
    while !isempty(frontier)
        σ = pop!(frontier)
        for γ in gens
            τ = γ[σ]
            τ in group || (push!(group, τ); push!(frontier, τ))
        end
    end
    return collect(group)
end

"""All edge bijections rows of H(G) → reference edges that are isomorphisms of multigraphs."""
function edge_isomorphisms(G::GGraph, nH::Int, edges::Vector{Tuple{Int,Int}})
    n1, e1 = H_edge_list(G)
    X1, X2 = multigraph(n1, e1), multigraph(nH, edges)
    c1, c2 = canonize(X1), canonize(X2)
    c1.digest == c2.digest || return Vector{Int}[]
    ψ = isomorphism_from(c1, c2)
    β = [ψ[n1+i] - nH for i in 1:length(e1)]
    return [σ[β] for σ in edge_automorphisms(nH, edges)]
end

"""Half-edges (edge, end) at vertex u, excluding the edge `skip`."""
function half_edges(edges::Vector{Tuple{Int,Int}}, u::Int, skip::Int)
    hs = Tuple{Int,Int}[]
    for (i, (a, b)) in enumerate(edges)
        i == skip && continue
        a == u && push!(hs, (i, 1))
        b == u && push!(hs, (i, 2))
    end
    return hs
end

"""A flip: contract edge e = (u, v) and re-expand with u keeping half-edges `keepu`, v keeping `keepv`."""
struct Flip
    e::Int
    keepu::Vector{Tuple{Int,Int}}
    keepv::Vector{Tuple{Int,Int}}
end

"""The two flips of a non-loop edge e."""
function flips(edges::Vector{Tuple{Int,Int}}, e::Int)
    u, v = edges[e]
    u == v && return Flip[]
    hu, hv = half_edges(edges, u, e), half_edges(edges, v, e)
    (length(hu) == 2 && length(hv) == 2) || error("not trivalent")
    return [Flip(e, [hu[1], hv[1]], [hu[2], hv[2]]), Flip(e, [hu[1], hv[2]], [hu[2], hv[1]])]
end

function apply_flip(edges::Vector{Tuple{Int,Int}}, f::Flip)
    u, v = edges[f.e]
    out = copy(edges)
    setend!(h, w) = (out[h[1]] = h[2] == 1 ? (w, out[h[1]][2]) : (out[h[1]][1], w))
    for h in f.keepu
        setend!(h, u)
    end
    for h in f.keepv
        setend!(h, v)
    end
    return out
end

"""The pairing of edge labels {{a, c}, {b, d}} produced by a flip (as sorted pairs)."""
flip_pairing(f::Flip) = sort([sort([f.keepu[1][1], f.keepu[2][1]]), sort([f.keepv[1][1], f.keepv[2][1]])])

"""
    flip_path(nH, start, target_digest; maxstates) -> Vector{Flip} or nothing

Shortest sequence of flips from the concrete multigraph `start` to a graph with H-digest
`target_digest` (breadth-first search over isomorphism classes).
"""
function flip_path(nH::Int, start::Vector{Tuple{Int,Int}}, target::UInt128; maxstates::Int=10^7)
    d0 = canonize(multigraph(nH, start)).digest
    d0 == target && return Flip[]
    parent = Dict{UInt128,Tuple{UInt128,Flip}}()
    graph = Dict{UInt128,Vector{Tuple{Int,Int}}}(d0 => start)
    queue = [d0]
    head = 1
    while head <= length(queue)
        dcur = queue[head]
        head += 1
        es = graph[dcur]
        for e in eachindex(es), f in flips(es, e)
            es2 = apply_flip(es, f)
            d2 = canonize(multigraph(nH, es2)).digest
            haskey(graph, d2) && continue
            graph[d2] = es2
            parent[d2] = (dcur, f)
            if d2 == target
                path = Flip[]
                x = d2
                while x != d0
                    (px, fx) = parent[x]
                    pushfirst!(path, fx)
                    x = px
                end
                return path
            end
            push!(queue, d2)
            length(graph) > maxstates && return nothing
        end
    end
    return nothing
end

# ---------------------------------------------------------------------------------------------
# the fibre over a caterpillar point

"""
    caterpillar_fibre(E, y) -> Vector{FibrePoint}

The fibre over the point y of the caterpillar-of-loops cone (reference labelling `caterpillar_H`):
the ballot-sequence seeds with all their placements; Σ |Mult| must equal C_{g/2}.
"""
function caterpillar_fibre(E::EngineA, y::Vector{QQ}; edges::Vector{Tuple{Int,Int}}=caterpillar_H(E.g)[2])
    g = E.g
    nH = 2g - 2
    v = zeros(QQ, length(y))
    pts = Dict{UInt128,FibrePoint}()
    for b in ballot_sequences(g)
        M = caterpillar_seed(g, b)
        G = analyze_graph(M)
        A = length_matrix(G, M.ne, M.d)
        for β in edge_isomorphisms(G, nH, edges)
            x = rsolve(A, y[β])
            all(>(0), x) || continue
            for p in fibre_points(M, x, y, v, g, nH, edges)
                pts[p.metric] = p
            end
        end
    end
    out = collect(values(pts))
    fibre_sum(out) == catalan(g ÷ 2) || error("caterpillar fibre has Σ|Mult| = $(fibre_sum(out)) ≠ C_$(g÷2)")
    return out
end

# ---------------------------------------------------------------------------------------------
# crossing walls

"""Chambers adjacent to the wall of point p at edge t, as fibre points at y (new coordinate 0)."""
function wall_chambers(E::EngineA, p::FibrePoint, t::Int)
    res = deform_edge(E, p.M, t, p.digest)
    res.status == :ok || error("contracting edge $t is not a wall ($(res.status))")
    xw = [p.x[i] for i in eachindex(p.x) if i != t]
    any(<=(0), xw) && throw(NonGeneric("wall point not in the interior of the wall"))
    return res, xw
end

"""
Process the points arriving at one T wall at parameter s (current y, direction v): returns the
outgoing points and a list of anomalies.
"""
function cross_T_wall(E::EngineA, group::Vector{Tuple{FibrePoint,Int}}, y::Vector{QQ}, v::Vector{QQ},
    nH::Int, edges::Vector{Tuple{Int,Int}}, s::QQ)
    p, t = group[1]
    res, xw = wall_chambers(E, p, t)
    anomalies = String[]
    res.wall.kind == :T || push!(anomalies, "interior wall of kind $(res.wall.kind)")
    ins = Dict{UInt128,FibrePoint}()
    outs = Dict{UInt128,FibrePoint}()
    for ch in res.uniq
        Mψ = dtm_to_gluing(ch.Tp, ch.Gp, E.d)
        for q in fibre_points(Mψ, vcat(xw, zero(QQ)), y, v, E.g, nH, edges; s)
            dnew = q.dx[end]
            dnew == 0 && throw(NonGeneric("path tangent to a wall"))
            (dnew > 0 ? outs : ins)[q.metric] = q
        end
    end
    sin, sout = fibre_sum(values(ins)), fibre_sum(values(outs))
    sin == sout || push!(anomalies, "T wall: incoming Σ|Mult| $sin ≠ outgoing $sout")
    tracked = Set(q.metric for (q, _) in group)
    tracked == Set(keys(ins)) || push!(anomalies, "T wall: tracked incoming points ≠ incoming chambers")
    return collect(values(outs)), anomalies
end

"""
Process the points arriving at a 4-valent wall at the end of a segment that contracts the
reference edge f.e; the outgoing chambers are those whose resolution has the flip's pairing.
`y` is the face point, `v2` the direction of the next segment (in the flipped labelling).
"""
function cross_N_wall(E::EngineA, group::Vector{Tuple{FibrePoint,Int}}, f::Flip, y::Vector{QQ},
    v2::Vector{QQ}, edges::Vector{Tuple{Int,Int}})
    p, t = group[1]
    res, xw = wall_chambers(E, p, t)
    W = res.wall
    anomalies = String[]
    W.kind == :N || push!(anomalies, "face wall of kind $(W.kind)")
    # reference label of each H0 row: match H0 row lengths with the nonzero coordinates of y
    L = lcm_upto(E.d)
    ℓ0 = (QQ.(W.rowsL0) .// L) * xw
    nz = [i for i in eachindex(y) if i != f.e]
    lab = nz[match_rows(ℓ0, y[nz])]
    four = W.A4edges
    labels = [lab[W.row_of_edge[e]] for e in four]
    pairing(j) = sort([sort([labels[1], labels[1+j]]), sort([labels[k] for k in 2:4 if k != 1 + j])])
    # the incoming side: the pairing of H before the flip (half-edges at the two ends of e)
    u, w = edges[f.e]
    src = sort([sort([h[1] for h in half_edges(edges, u, f.e)]), sort([h[1] for h in half_edges(edges, w, f.e)])])
    tgt = flip_pairing(f)
    jt = [j for j in 1:3 if pairing(j) == tgt]
    js = [j for j in 1:3 if pairing(j) == src]
    isempty(jt) && push!(anomalies, "no resolution type matches the flip")
    outs = Dict{UInt128,FibrePoint}()
    nin = Int128(0)
    for ch in res.uniq
        if ch.ctype in js
            nin += ch.mult
        end
        ch.ctype in jt || continue
        Mψ = dtm_to_gluing(ch.Tp, ch.Gp, E.d)
        for q in fibre_points(Mψ, vcat(xw, zero(QQ)), y, v2, E.g, 2E.g - 2, apply_flip(edges, f))
            q.dx[end] > 0 || push!(anomalies, "N wall: new edge not growing")
            outs[q.metric] = q
        end
    end
    sout = fibre_sum(values(outs))
    sin = fibre_sum(q for (q, _) in group)
    sin == sout || push!(anomalies, "N wall: incoming Σ|Mult| $sin ≠ outgoing $sout (types src $js tgt $jt)")
    nin == sin || push!(anomalies, "N wall: tracked incoming Σ|Mult| $sin ≠ chambers of the source type $nin")
    return collect(values(outs)), anomalies
end

"""
    lift_segment!(E, pts, y0, y1; flip=nothing, edges, v2=nothing) -> (pts, anomalies)

Move the fibre from y0 to y1 (reference labelling `edges`). With `flip`, y1 lies on the face
y_e = 0 (e = flip.e) and the points are carried across into the flipped cone, aimed at direction
`v2` (in the flipped labelling).
"""
function lift_segment!(E::EngineA, pts::Vector{FibrePoint}, y0::Vector{QQ}, y1::Vector{QQ};
    flip::Union{Flip,Nothing}=nothing, edges::Vector{Tuple{Int,Int}}, v2=nothing)
    v = y1 - y0
    for p in pts
        redirect!(p, v)
    end
    anomalies = String[]
    s = zero(QQ)
    while true
        maybe_gc!()
        times = [exit_time(p, s) for p in pts]
        sstar = minimum((τ for (τ, _) in times if τ !== nothing); init=QQ(2))
        if sstar > 1
            # nobody leaves before the end of the segment
            flip === nothing || push!(anomalies, "points did not reach the face")
            for p in pts
                p.x += (1 - s) * p.dx
            end
            return pts, anomalies
        end
        for p in pts
            p.x += (sstar - s) * p.dx
        end
        s = sstar
        ycur = y0 + s * v
        events = [(pts[i], times[i][2]) for i in eachindex(pts) if times[i][1] == sstar]
        rest = [pts[i] for i in eachindex(pts) if times[i][1] != sstar]
        if sstar == 1 && flip !== nothing
            # all points must arrive at the face together
            isempty(rest) || push!(anomalies, "$(length(rest)) points did not reach the face")
            groups = Dict{UInt128,Vector{Tuple{FibrePoint,Int}}}()
            for (p, t) in events
                M0, _ = limit(p.M, t)
                G0 = compute_core!(build_graph(M0))
                xw = [p.x[i] for i in eachindex(p.x) if i != t]
                push!(get!(groups, metric_digest(M0, G0, xw), Tuple{FibrePoint,Int}[]), (p, t))
            end
            yF = copy(ycur)
            yF[flip.e] = 0
            newpts = Dict{UInt128,FibrePoint}()
            for grp in values(groups)
                outs, an = cross_N_wall(E, grp, flip, yF, v2, edges)
                append!(anomalies, an)
                for q in outs
                    newpts[q.metric] = q
                end
            end
            return collect(values(newpts)), anomalies
        end
        sstar == 1 && flip === nothing && return pts, anomalies
        groups = Dict{UInt128,Vector{Tuple{FibrePoint,Int}}}()
        for (p, t) in events
            M0, _ = limit(p.M, t)
            G0 = compute_core!(build_graph(M0))
            xw = [p.x[i] for i in eachindex(p.x) if i != t]
            push!(get!(groups, metric_digest(M0, G0, xw), Tuple{FibrePoint,Int}[]), (p, t))
        end
        newpts = Dict{UInt128,FibrePoint}(q.metric => q for q in rest)
        for grp in values(groups)
            outs, an = cross_T_wall(E, grp, ycur, v, 2E.g - 2, edges, s)
            append!(anomalies, an)
            for q in outs
                haskey(newpts, q.metric) && push!(anomalies, "outgoing point already present")
                newpts[q.metric] = q
            end
        end
        pts = collect(values(newpts))
        fibre_sum(pts) == catalan(E.g ÷ 2) ||
            error("Σ|Mult| = $(fibre_sum(pts)) ≠ C_$(E.g ÷ 2) after a T wall at s = $s; anomalies: $(join(first(anomalies, 3), " | "))")
    end
end

random_point(rng, n; lo=1, hi=10^6) = QQ.(rand(rng, lo:hi, n))

"""
    lift_to_type(E, target_digest, rng) -> (pts, edges, y, anomalies)

The full fibre over a random generic point y of the cone C_H of the type with H-digest
`target_digest`, by path lifting from a random point of the caterpillar cone along a shortest
flip path. `edges` is the reference labelling of H at the end of the path.
"""
function lift_to_type(E::EngineA, target::UInt128, rng::AbstractRNG; maxstates::Int=10^7)
    g = E.g
    nH, edges = caterpillar_H(g)
    path = flip_path(nH, edges, target; maxstates)
    path === nothing && error("no flip path found")
    y = random_point(rng, 3g - 3)
    pts = caterpillar_fibre(E, y)
    anomalies = String[]
    for f in path
        yF = random_point(rng, 3g - 3)
        yF[f.e] = 0
        edges2 = apply_flip(edges, f)
        ynext = random_point(rng, 3g - 3)
        pts, an = lift_segment!(E, pts, y, yF; flip=f, edges=edges, v2=ynext - yF)
        append!(anomalies, an)
        # walk into the new cone
        pts, an = lift_segment!(E, pts, yF, ynext; edges=edges2)
        append!(anomalies, an)
        edges, y = edges2, ynext
        fibre_sum(pts) == catalan(g ÷ 2) || push!(anomalies, "Σ|Mult| = $(fibre_sum(pts)) after flip of edge $(f.e)")
    end
    return pts, edges, y, anomalies
end

# ---------------------------------------------------------------------------------------------
# constructive flip paths (any genus)

"""Half-edges at u in a concrete multigraph, excluding edge e (for recording inverse flips)."""
_halves(edges, u, e) = half_edges(edges, u, e)

"""Vertices carrying a loop."""
loop_vertices(edges) = Set(a for (a, b) in edges if a == b)

"""A shortest cycle of length ≥ 2 (as a list of edge indices in order) or nothing."""
function shortest_nonloop_cycle(nH::Int, edges::Vector{Tuple{Int,Int}})
    best = nothing
    for (e0, (a, b)) in enumerate(edges)
        a == b && continue
        # shortest path from b back to a avoiding edge e0 (BFS on edges)
        prev = Dict{Int,Tuple{Int,Int}}(b => (0, 0))
        queue = [b]
        head = 1
        while head <= length(queue)
            x = queue[head]
            head += 1
            x == a && break
            for (i, (p, q)) in enumerate(edges)
                (i == e0 || p == q) && continue
                y = p == x ? q : (q == x ? p : 0)
                (y == 0 || haskey(prev, y)) && continue
                prev[y] = (x, i)
                push!(queue, y)
            end
        end
        haskey(prev, a) || continue
        cyc = [e0]
        x = a
        while x != b
            (px, i) = prev[x]
            push!(cyc, i)
            x = px
        end
        if best === nothing || length(cyc) < length(best)
            best = cyc
        end
    end
    return best
end

"""
    path_to_caterpillar(nH, edges) -> (flips, final_edges)

A sequence of flips from the concrete multigraph `edges` to a caterpillar of loops: first shorten
shortest non-loop cycles until all of the genus sits in loops (a tree of loops), then move the
loop-free vertices onto a longest path by nearest-neighbour interchanges.
"""
function path_to_caterpillar(nH::Int, edges::Vector{Tuple{Int,Int}})
    flipsdone = Flip[]
    es = copy(edges)
    g = length(es) - nH + 1
    # phase 1: create loops
    while length(loop_vertices(es)) < g
        cyc = shortest_nonloop_cycle(nH, es)
        cyc === nothing && error("no cycle found")
        e = cyc[1]
        u, v = es[e]
        # the cycle edges at u and at v other than e (consecutive in the cycle)
        cu = [h for h in half_edges(es, u, e) if h[1] in cyc]
        cv = [h for h in half_edges(es, v, e) if h[1] in cyc]
        ou = [h for h in half_edges(es, u, e) if !(h in cu)]
        ov = [h for h in half_edges(es, v, e) if !(h in cv)]
        if length(cyc) == 2
            # double edge e, a: put both ends of a at u
            f = Flip(e, [cu[1], cv[1]], [ou[1], ov[1]])
        else
            f = Flip(e, [cu[1], cv[1]], [ou[1], ov[1]])
        end
        push!(flipsdone, f)
        es = apply_flip(es, f)
    end
    # phase 2: caterpillar by nearest-neighbour interchanges on the tree of loop-free vertices
    while true
        lv = loop_vertices(es)
        internal = [x for x in 1:nH if !(x in lv)]
        nbrs(x) = [p == x ? q : p for (p, q) in es if (p == x) ⊻ (q == x)]
        inner(x) = [y for y in nbrs(x) if !(y in lv)]
        # longest path among internal vertices (tree): double BFS
        function farthest(s)
            dist = Dict(s => 0); par = Dict(s => 0); q = [s]; h = 1
            while h <= length(q)
                x = q[h]; h += 1
                for y in inner(x)
                    haskey(dist, y) && continue
                    dist[y] = dist[x] + 1; par[y] = x; push!(q, y)
                end
            end
            far = q[end]
            return far, par
        end
        isempty(internal) && break
        a, _ = farthest(internal[1])
        b, par = farthest(a)
        spine = [b]
        while spine[end] != a
            push!(spine, par[spine[end]])
        end
        onspine = Set(spine)
        off = [(s, w) for s in spine for w in inner(s) if !(w in onspine)]
        isempty(off) && break
        s, w = off[1]
        e = findfirst(t -> Set(t) == Set((s, w)), es)
        ps = [h for h in half_edges(es, s, e)]                  # the two spine edges at s
        ws = half_edges(es, w, e)                                # the two subtrees at w
        u = es[e][1]
        hs_u = u == s ? ps : ws
        hs_v = u == s ? ws : ps
        f = Flip(e, [hs_u[1], hs_v[1]], [hs_u[2], hs_v[2]])
        push!(flipsdone, f)
        es = apply_flip(es, f)
    end
    canonize(multigraph(nH, es)).digest == canonize(multigraph(caterpillar_H(g)...)).digest ||
        error("path_to_caterpillar did not reach the caterpillar")
    return flipsdone, es
end

"""
    reverse_flips(edges, flips) -> (start_edges, reversed_flips)

Given flips taking `edges` to some graph G_k, the flips taking G_k back to `edges`.
"""
function reverse_flips(edges::Vector{Tuple{Int,Int}}, flipseq::Vector{Flip})
    es = copy(edges)
    inv = Flip[]
    for f in flipseq
        u, v = es[f.e]
        push!(inv, Flip(f.e, half_edges(es, u, f.e), half_edges(es, v, f.e)))
        es = apply_flip(es, f)
    end
    return es, reverse(inv)
end

"""
    lift_along(E, start_edges, flipseq, rng) -> (pts, edges, y, anomalies)

Lift the fibre over a random point of the caterpillar cone (concrete labelling `start_edges`,
isomorphic to the caterpillar of loops) along the flips `flipseq`.
"""
function lift_along(E::EngineA, start_edges::Vector{Tuple{Int,Int}}, flipseq::Vector{Flip}, rng::AbstractRNG;
    io::Union{IO,Nothing}=nothing)
    g = E.g
    edges = start_edges
    y = random_point(rng, 3g - 3)
    pts = caterpillar_fibre(E, y; edges=start_edges)
    anomalies = String[]
    for f in flipseq
        yF = random_point(rng, 3g - 3)
        yF[f.e] = 0
        edges2 = apply_flip(edges, f)
        ynext = random_point(rng, 3g - 3)
        pts, an = lift_segment!(E, pts, y, yF; flip=f, edges=edges, v2=ynext - yF)
        append!(anomalies, an)
        pts, an = lift_segment!(E, pts, yF, ynext; edges=edges2)
        append!(anomalies, an)
        edges, y = edges2, ynext
        fibre_sum(pts) == catalan(g ÷ 2) ||
            error("Σ|Mult| = $(fibre_sum(pts)) after flip of edge $(f.e); anomalies: $(join(first(anomalies, 3), " | "))")
        io === nothing || (println(io, "  flip $(f.e): $(length(pts)) points, Σ|Mult| $(fibre_sum(pts)), anomalies $(length(anomalies))"); flush(io))
        GC.gc()     # big-rational garbage is only reclaimed by full collections
    end
    return pts, edges, y, anomalies
end

"""
    lift_to_graph(E, nH, target_edges, rng) -> (pts, edges, y, anomalies)

The full fibre over a random point of the cone of the concrete multigraph `target_edges`, lifted
from the caterpillar along the reversed constructive path.
"""
function lift_to_graph(E::EngineA, nH::Int, target::Vector{Tuple{Int,Int}}, rng::AbstractRNG;
    io::Union{IO,Nothing}=nothing)
    fl, _ = path_to_caterpillar(nH, target)
    start, back = reverse_flips(target, fl)
    return lift_along(E, start, back, rng; io)
end

# ---------------------------------------------------------------------------------------------
# fibres over arbitrary points of an open cone C_H (e.g. integral points, which mostly lie on walls)

"""Contract all T-edges of length 0: the limit metric morphism (M_lim, x_lim)."""
function limit_point(M::GluingDatum, x::Vector{QQ})
    while true
        t = findfirst(==(0), x)
        t === nothing && return M, x
        M, _ = limit(M, t)
        x = [x[i] for i in eachindex(x) if i != t]
    end
end

"""A point of the fibre over y: the limit metric morphism and its local degree."""
struct FibreAtPoint
    M::GluingDatum             # limit gluing datum (zero-length T-edges contracted)
    x::Vector{QQ}              # its T-edge lengths (all > 0)
    mult::Int128               # local degree = Σ |Mult| of the chambers converging to it
    chambers::Vector{FibrePoint}
    on_wall::Bool              # some T-edge of a converging chamber has length 0
    cycle_dilated::Bool        # an H-edge on a cycle contains a G-edge of index ≥ 2 (in the limit)
end

"""Edges of H of the graph G that contain a G-edge of index ≥ 2 and are not bridges."""
function graph_cycle_dilated(G::GGraph)
    nH, edges = H_edge_list(G)
    br = H_bridges(nH, edges)
    return any(!br[i] && any(G.em[e] >= 2 for e in h.path) for (i, h) in enumerate(G.hedges))
end

copy_point(p::FibrePoint) = FibrePoint(p.M, p.G, p.digest, p.A, p.mult, copy(p.x), copy(p.dx), p.perm, p.metric)

"""
    fibre_over(E, pts, y0, y, edges) -> Vector{FibreAtPoint}

The fibre over the point y of the open cone (reference labelling `edges`), from the fibre `pts`
over the generic point y0 of the same cone: the points are moved along the segment y0 → y and the
arriving chambers are grouped by their limit; local degrees are sums of |Mult|. `pts` is not
modified.
"""
function fibre_over(E::EngineA, pts::Vector{FibrePoint}, y0::Vector{QQ}, y::Vector{QQ},
    edges::Vector{Tuple{Int,Int}})
    all(>(0), y) || throw(ArgumentError("y must lie in the open cone"))
    moved, an = lift_segment!(E, [copy_point(p) for p in pts], y0, y; edges)
    isempty(an) || error("anomalies while moving to y: $(join(first(an, 3), " | "))")
    groups = Dict{UInt128,Vector{FibrePoint}}()
    lims = Dict{UInt128,Tuple{GluingDatum,Vector{QQ},Bool}}()
    for p in moved
        Ml, xl = limit_point(p.M, p.x)
        Gl = compute_core!(build_graph(Ml))
        key = metric_digest(Ml, Gl, xl)
        push!(get!(groups, key, FibrePoint[]), p)
        lims[key] = (Ml, xl, any(==(0), p.x))
    end
    out = FibreAtPoint[]
    for (key, ps) in groups
        Ml, xl, onw = lims[key]
        push!(out, FibreAtPoint(Ml, xl, fibre_sum(ps), ps, onw, graph_cycle_dilated(analyze_graph(Ml))))
    end
    sum(f.mult for f in out) == catalan(E.g ÷ 2) || error("fibre over y has Σ local degrees ≠ C_$(E.g ÷ 2)")
    return out
end

"""strict: every point has local degree ≠ 1; relaxed: every degree-1 point is cycle-dilated."""
fibre_predicates(F::Vector{FibreAtPoint}) =
    (strict=all(f.mult != 1 for f in F), relaxed=all(f.mult != 1 || f.cycle_dilated for f in F),
     mults=sort([Int(f.mult) for f in F]), on_wall=count(f.on_wall for f in F))

"""
    all_types(g) -> Vector{Vector{Tuple{Int,Int}}}

One concrete multigraph for every trivalent graph type of genus g (connected, loops and multiple
edges allowed), by breadth-first search over flips from the caterpillar of loops (the flip graph is
connected). Counts: 2, 5, 17, 71, 388, 2592, 21096 for g = 2..8 (OEIS A005967).
"""
function all_types(g::Int)
    nH, start = caterpillar_H(g)
    seen = Dict{UInt128,Vector{Tuple{Int,Int}}}(canonize(multigraph(nH, start)).digest => start)
    queue = [start]
    head = 1
    while head <= length(queue)
        es = queue[head]
        head += 1
        for e in eachindex(es), f in flips(es, e)
            es2 = apply_flip(es, f)
            d2 = canonize(multigraph(nH, es2)).digest
            haskey(seen, d2) && continue
            seen[d2] = es2
            push!(queue, es2)
        end
    end
    return queue
end
