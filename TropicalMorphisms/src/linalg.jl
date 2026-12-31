# Edge-length matrix, row scaling and exact determinants.
#
# The edge-length matrix A has a row for every edge h of H and a column for every edge t of T:
#     a_{h,t} = Σ_{e ∈ h, φ(e) = t} 1 / m(e).
# We work with the integer matrix L·A, L = lcm(1..d), and with the row-scaled integer matrix B:
# row h of A multiplied by the least positive integer d_h making it integral. Then
# det B = D · det A with D = Π d_h, and Mult = (D / 2^{l(T)}) det A = det B / 2^{l(T)}.
# No floating point anywhere.

lcm_upto(d::Integer) = reduce(lcm, 1:d; init=1)

"""
    row_numerators(G, M, L) -> Matrix{Int}

The matrix L·A (rows = edges of H in the order of `G.hedges`, columns = edges of T).
"""
function row_numerators(G::GGraph, M::GluingDatum, L::Int=lcm_upto(M.d))
    R = zeros(Int, length(G.hedges), M.ne)
    for (i, h) in enumerate(G.hedges)
        for e in h.path
            R[i, G.et[e]] += L ÷ G.em[e]
        end
    end
    return R
end

"""
    scale_rows(R, L) -> (B, ds)

Row-scaled integer matrix `B` (row i of A = R/L times d_i) and the vector of row scalings d_i.
"""
function scale_rows(R::Matrix{Int}, L::Int)
    B = similar(R)
    ds = zeros(Int, size(R, 1))
    for i in axes(R, 1)
        g = L
        for x in view(R, i, :)
            x != 0 && (g = gcd(g, x))
        end
        di = L ÷ g
        ds[i] = di
        for j in axes(R, 2)
            B[i, j] = R[i, j] ÷ g
        end
    end
    return B, ds
end

"""
    exact_det(B::Matrix{Int}) -> Int128

Exact determinant by fraction-free Gaussian elimination (Bareiss) in `Int128` with overflow
checks, falling back to `BigInt` arithmetic on overflow of intermediate values. The result is
returned as an `Int128` (for edge-length matrices |det B| = |Mult|·2^l(T) is small); an error is
raised if it does not fit. Avoiding BigInt results matters: Julia 1.13's GC miscounts BigInt
memory, which makes long runs stop collecting garbage.
"""
function exact_det(B::AbstractMatrix{<:Integer})
    n = size(B, 1)
    n == size(B, 2) || throw(DimensionMismatch("matrix is not square"))
    n == 0 && return Int128(1)
    # strip rows and columns with a single nonzero entry (Laplace expansion along them); the
    # edge-length matrices are very sparse, so the remaining core is small
    factor, core = _strip_singletons(B)
    factor == 0 && return Int128(0)
    isempty(core) && return factor
    r = _bareiss(Int128.(core))
    r === nothing || return Base.checked_mul(factor, r)
    return Base.checked_mul(factor, Int128(_bareiss(BigInt.(core))))
end

# Returns (factor, core) with det(B) = factor * det(core); factor = 0 means det(B) = 0.
function _strip_singletons(B::AbstractMatrix{<:Integer})
    n = size(B, 1)
    rows = collect(1:n)
    cols = collect(1:n)
    factor = Int128(1)
    changed = true
    while changed && !isempty(rows)
        changed = false
        # a row with exactly one nonzero entry among the active columns
        for (ip, i) in enumerate(rows)
            nz = 0; jp = 0
            for (k, j) in enumerate(cols)
                if B[i, j] != 0
                    nz += 1; jp = k
                    nz > 1 && break
                end
            end
            nz == 0 && return Int128(0), Matrix{Int}(undef, 0, 0)
            if nz == 1
                factor = Base.checked_mul(factor, Int128((iseven(ip + jp) ? 1 : -1) * B[i, cols[jp]]))
                deleteat!(rows, ip); deleteat!(cols, jp)
                changed = true
                break
            end
        end
        changed && continue
        for (jp, j) in enumerate(cols)
            nz = 0; ip = 0
            for (k, i) in enumerate(rows)
                if B[i, j] != 0
                    nz += 1; ip = k
                    nz > 1 && break
                end
            end
            nz == 0 && return Int128(0), Matrix{Int}(undef, 0, 0)
            if nz == 1
                factor = Base.checked_mul(factor, Int128((iseven(ip + jp) ? 1 : -1) * B[rows[ip], j]))
                deleteat!(rows, ip); deleteat!(cols, jp)
                changed = true
                break
            end
        end
    end
    return factor, Matrix{Int}(B[rows, cols])
end

function _bareiss(A::Matrix{T}) where {T<:Integer}
    n = size(A, 1)
    sgn = 1
    prev = one(T)
    for k in 1:n-1
        if A[k, k] == 0
            piv = 0
            for i in k+1:n
                if A[i, k] != 0
                    piv = i
                    break
                end
            end
            piv == 0 && return zero(T)
            for j in k:n
                A[k, j], A[piv, j] = A[piv, j], A[k, j]
            end
            sgn = -sgn
        end
        akk = A[k, k]
        for i in k+1:n
            aik = A[i, k]
            for j in k+1:n
                if T === BigInt
                    A[i, j] = div(A[i, j] * akk - aik * A[k, j], prev)
                else
                    p1, o1 = Base.Checked.mul_with_overflow(A[i, j], akk)
                    p2, o2 = Base.Checked.mul_with_overflow(aik, A[k, j])
                    s, o3 = Base.Checked.sub_with_overflow(p1, p2)
                    (o1 | o2 | o3) && return nothing
                    A[i, j] = div(s, prev)
                end
            end
            A[i, k] = zero(T)
        end
        prev = akk
    end
    return sgn > 0 ? A[n, n] : -A[n, n]
end

"""
    exact_rank(B) -> Int

Rank of an integer matrix, by fraction-free elimination over `BigInt`.
"""
function exact_rank(B::AbstractMatrix{<:Integer})
    A = BigInt.(B)
    m, n = size(A)
    r = 0
    for j in 1:n
        piv = 0
        for i in r+1:m
            if A[i, j] != 0
                piv = i
                break
            end
        end
        piv == 0 && continue
        r += 1
        if piv != r
            for k in 1:n
                A[r, k], A[piv, k] = A[piv, k], A[r, k]
            end
        end
        for i in r+1:m
            A[i, j] == 0 && continue
            f, p = A[i, j], A[r, j]
            for k in j:n
                A[i, k] = A[i, k] * p - A[r, k] * f
            end
        end
    end
    return r
end

"""
    edge_length_matrix(G, M) -> Matrix{Rational{Int}}

The edge-length matrix A itself (for display and tests).
"""
function edge_length_matrix(G::GGraph, M::GluingDatum)
    L = lcm_upto(M.d)
    return row_numerators(G, M, L) .// L
end
