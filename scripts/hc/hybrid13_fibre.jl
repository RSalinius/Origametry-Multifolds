# Inversion fibre of the 3-fold hybrid (AL6, AL8, AL1+AL10, AL6) over degree-13 targets.
# Unknowns (head: focus (o1, 0), vertex tangent y = a; lines L = (l1,l2,1), M = (m1,m2,1),
# directrix normal (d1, 1)):  o1, a, lam, l1, l2, m1, m2, q1, q2, s1, s2, T1, T2, wD   (14)
# slice: l1 fixed (the fibre over f moves only L, M and the tail line; fixing d1 is NOT transversal).  Equations: E(t_i) - lam * s(t_i) * f(t_i) = 0 at 14 sample points t_i, where
# s(t) = (t - o1)^2 + a^2 is the (spurious) squared normal of F1 and f has parameters p = coefficients.
# Start pair: random complex data x0, p0 = coefficients of E/s (monic normalisation via lam).
# NUMERICAL (monodromy), not certified.
using HomotopyContinuation, LinearAlgebra, Random
Random.seed!(parse(Int, get(ENV, "SEED", "1")))

function elim(t, o1, a, l1, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD)
    nn = (t - o1)^2 + a^2                  # |n_F1|^2 with n_F1 = (t - o1, a), F1 through (t, a)
    nF = (t - o1, a); wF = -((t - o1) * t + a * a)
    # reflection of Q in F1 (scaled by nn)
    sF = nF[1] * q1 + nF[2] * q2 + wF
    Qx = q1 * nn - 2 * sF * nF[1]; Qy = q2 * nn - 2 * sF * nF[2]
    n2 = (Qx - s1 * nn, Qy - s2 * nn); mid = (Qx + s1 * nn, Qy + s2 * nn)
    F2 = (2 * nn * n2[1], 2 * nn * n2[2], -(n2[1] * mid[1] + n2[2] * mid[2]))
    n3 = (-n2[2], n2[1])
    k = d1 * n3[1] + 1 * n3[2]
    nn3 = n3[1]^2 + n3[2]^2
    cnum = nn3 * (d1 * T1 + T2 + wD) - 2 * (n3[1] * T1 + n3[2] * T2) * k
    L = (l1, l2, 1); M = (m1, m2, 1)
    X = (F2[2] * L[3] - F2[3] * L[2], F2[3] * L[1] - F2[1] * L[3], F2[1] * L[2] - F2[2] * L[1])
    ns = (n3[1] * X[1] + n3[2] * X[2]) * 2 * k + cnum * X[3]
    Xp = (X[1] * nn3 * 2 * k - 2 * ns * n3[1], X[2] * nn3 * 2 * k - 2 * ns * n3[2], X[3] * nn3 * 2 * k)
    return M[1] * Xp[1] + M[2] * Xp[2] + M[3] * Xp[3]
end

@var o1 a lam d1 l2 m1 m2 q1 q2 s1 s2 T1 T2 wD
@var p[1:14]
l1v = 0.7 + 0.3im
xs = [o1, a, lam, d1, l2, m1, m2, q1, q2, s1, s2, T1, T2, wD]
ts = [cis(2pi * (j + 0.25) / 14) for j in 0:13]
fpoly(t) = sum(p[i] * t^(i - 1) for i in 1:14)
eqs0 = [elim(t, o1, a, l1v, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD) - lam * ((t - o1)^2 + a^2) * fpoly(t) for t in ts]
F = System(eqs0; variables = xs, parameters = p)

# start pair: random data, then p0 = coefficients of E/(lam s) by interpolation at 14 points
x0 = 0.6 .* randn(ComplexF64, 14)
function target_coeffs(x)
    o1v, av, lamv = x[1], x[2], x[3]
    vals = [elim(t, o1v, av, l1v, x[5], x[6], x[7], x[8], x[9], x[10], x[11], x[12], x[13], x[4], x[14]) /
            (lamv * ((t - o1v)^2 + av^2)) for t in ts]
    V = [t^(i - 1) for t in ts, i in 1:14]
    return V \ vals
end
p0 = target_coeffs(x0)
# rescale each equation by the size of its first term at the start point (conditioning)
sc = [abs(elim(t, x0[1], x0[2], l1v, x0[5], x0[6], x0[7], x0[8], x0[9], x0[10], x0[11], x0[12], x0[13], x0[4], x0[14])) for t in ts]
F = System([e / s for (e, s) in zip(eqs0, sc)]; variables = xs, parameters = p)
J = jacobian(InterpretedSystem(F), x0, p0); sv = svdvals(J)
println("rescaled: residual ", norm(F(x0, p0)), " singular values ", sv[1], " ... ", sv[end-1:end])
println("start residual: ", norm(F(x0, p0)))
# check: E/s really is a polynomial of degree 13 (residual of interpolation at extra points)
textra = [0.37 + 0.11im, -1.7 + 0.4im]
for t in textra
    val = elim(t, x0[1], x0[2], l1v, x0[5], x0[6], x0[7], x0[8], x0[9], x0[10], x0[11], x0[12], x0[13], x0[4], x0[14]) / (x0[3] * ((t - x0[1])^2 + x0[2]^2))
    println("interp check: ", abs(val - sum(p0[i] * t^(i - 1) for i in 1:14)) / abs(val))
end
res = monodromy_solve(F, [x0], p0; max_loops_no_progress = 8, compile = false, show_progress = false)
println("monodromy: ", length(solutions(res)), " solutions in the slice fibre (l1 fixed); ", res.statistics)
