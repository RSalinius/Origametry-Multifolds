# Monodromy for the hybrid inversion fibre over degree-13 targets, slice l1 = 7/10, from the exact
# rational start of hybrid13_export_start.py; equations and variables equilibrated.
# Output: number of solutions found and number of distinct "cores" (o1, a, q1, q2, s1, s2, T1, T2, d1).
# NUMERICAL (monodromy), not certified.
using HomotopyContinuation, LinearAlgebra, Random
Random.seed!(parse(Int, get(ENV, "SEED", "1")))
include(joinpath(@__DIR__, "hybrid13_start.jl"))
include(joinpath(@__DIR__, "hybrid13_elim.jl"))
@var y[1:14] p[1:14]
cs = [max(abs(v), 0.5) for v in x0]                  # variable scales
xs = cs .* y
o1, a, lam, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD = xs
fpoly(t) = sum(p[i] * t^(i - 1) for i in 1:14)
eqs0 = [elim(t, o1, a, l1v, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD) - lam * ((t - o1)^2 + a^2) * fpoly(t) for t in ts]
y0 = x0 ./ cs
F0 = System(eqs0; variables = y, parameters = p)
J0 = jacobian(InterpretedSystem(F0), y0, p0)
rs = [norm(J0[i, :]) for i in 1:14]
F = System(eqs0 ./ rs; variables = y, parameters = p)
J = jacobian(InterpretedSystem(F), y0, p0); sv = svdvals(J)
println("residual ", norm(F(y0, p0)), "  cond ", sv[1] / sv[end], "  sv ", sv[end-2:end]); flush(stdout)
res = monodromy_solve(F, [y0], p0; max_loops_no_progress = parse(Int, get(ENV, "LOOPS", "15")), show_progress = false, timeout = parse(Float64, get(ENV, "TMAX", "2400")))
sols = solutions(res)
println("monodromy: ", length(sols), " solutions; ", res.statistics); flush(stdout)
cores = [round.(ComplexF64.((cs .* s)[[1, 2, 7, 8, 9, 10, 11, 12, 13]]); digits = 6) for s in sols]
ucores = unique(cores)
println("distinct cores: ", length(ucores)); flush(stdout)
# real solutions
nreal = count(s -> maximum(abs.(imag.(s))) < 1e-8, sols)
println("real solutions: ", nreal); flush(stdout)
