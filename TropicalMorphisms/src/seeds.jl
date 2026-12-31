# Caterpillar-of-loops seeds: one full-dimensional morphism per ballot sequence (Part II).

"""
    ballot_sequences(g) -> Vector{Vector{Int}}

All b ∈ {+1, -1}^g with b₁ = +1, b_g = -1, nonnegative partial sums and total 0
(C_{g/2} of them).
"""
function ballot_sequences(g::Int)
    out = Vector{Vector{Int}}()
    seq = Int[]
    function rec(s)
        if length(seq) == g
            s == 0 && push!(out, copy(seq))
            return
        end
        rem = g - length(seq)
        for b in (1, -1)
            s2 = s + b
            (s2 < 0 || s2 > rem - 1) && continue
            push!(seq, b)
            rec(s2)
            pop!(seq)
        end
    end
    rec(0)
    return [b for b in out if b[1] == 1 && b[end] == -1]
end

"""
    caterpillar_H(g) -> (nH, edges)

The genus-g caterpillar of loops: spine A₁ – B₂ – … – B_{g-1} – A_g, loops at A₁ and A_g, and a
lollipop (bridge B_i A_i plus a loop at A_i) at every B_i.
"""
function caterpillar_H(g::Int)
    A(i) = i
    B(i) = g + i - 1
    edges = Tuple{Int,Int}[(A(1), B(2))]
    for i in 2:g-2
        push!(edges, (B(i), B(i + 1)))
    end
    push!(edges, (B(g - 1), A(g)), (A(1), A(1)), (A(g), A(g)))
    for i in 2:g-1
        push!(edges, (B(i), A(i)), (A(i), A(i)))
    end
    return 2g - 2, edges
end

"""
    caterpillar_seed(g, b) -> GluingDatum

The caterpillar-of-loops morphism of degree d = g/2 + 1 for the ballot sequence `b`: the slopes
s_i = 1 + b₁ + … + b_i give the number of sheets over the spine edge i.
"""
function caterpillar_seed(g::Int, b::Vector{Int})
    d = g ÷ 2 + 1
    PT = parttable(d)
    length(b) == g || throw(ArgumentError("ballot sequence of the wrong length"))
    s = Dict{Int,Int}()
    run = 0
    for i in 1:g-1
        run += b[i]
        s[i] = 1 + run
    end
    (s[1] == 2 && s[g-1] == 2) || throw(ArgumentError("not a ballot sequence"))
    S = Dict(1 => [1, 2])
    Bset = Dict{Int,Vector{Int}}()
    nxt = 3
    for i in 2:g-1
        if s[i] == s[i-1] + 1
            Bset[i] = vcat(S[i-1], nxt)
            nxt += 1
            S[i] = copy(Bset[i])
        else
            Bset[i] = copy(S[i-1])
            S[i] = Bset[i][1:end-1]
        end
    end
    nxt == d + 1 || error("wrong degree")
    Lp = Dict(1 => S[1], g => S[g-1])
    for i in 2:g-1
        Lp[i] = sort(Bset[i])[1:2]
    end
    vid = Dict{Tuple{Char,Int},Int}()
    V(name) = get!(vid, name, length(vid) + 1)
    for i in 2:g-1
        V(('b', i))
    end
    for i in 1:g
        V(('u', i))
        V(('v', i))
    end
    ends = Tuple{Int,Int}[]
    pe = Int[]
    for i in 2:g-2
        push!(ends, (V(('b', i)), V(('b', i + 1))))
        push!(pe, partition_from_blocks(PT, [S[i]]))
    end
    for i in 1:g
        anchor = i == 1 ? 2 : (i == g ? g - 1 : i)
        push!(ends, (V(('b', anchor)), V(('u', i))))
        push!(pe, partition_from_blocks(PT, [Lp[i]]))
        push!(ends, (V(('u', i)), V(('v', i))))
        push!(pe, PT.discrete)
    end
    nv = length(vid)
    pv = fill(PT.discrete, nv)
    for i in 2:g-1
        pv[V(('b', i))] = partition_from_blocks(PT, [Bset[i]])
    end
    for i in 1:g
        pv[V(('u', i))] = partition_from_blocks(PT, [Lp[i]])
        pv[V(('v', i))] = partition_from_blocks(PT, [Lp[i]])
    end
    length(ends) == 3g - 3 || error("wrong number of edges")
    return GluingDatum(d, nv, length(ends), ends, pv, pe)
end
