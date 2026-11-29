# Count all complex solutions of the exported Alperin-Lang (n-2)-fold systems (total-degree homotopy).
# Usage: julia count_al.jl   (from scripts/hc)
using HomotopyContinuation
for n in (5, 6, 7)
    include(joinpath(@__DIR__, "al_system_n$(n).jl"))
    vs = [Variable(Symbol(s)) for s in vars_str]
    env = Dict(Symbol(s) => v for (s, v) in zip(vars_str, vs))
    ex(s) = eval(:(let $([:($(k) = $(v)) for (k, v) in env]...); $(Meta.parse(s)); end))
    F = System([ex(s) for s in eqs_str]; variables = vs)
    res = solve(F; show_progress = false)
    sols = solutions(res)
    nreal = length(real_solutions(res))
    println("n=$n: nonsingular finite solutions = $(nnonsingular(res)), singular = $(nsingular(res)), real = $nreal, paths = $(length(path_results(res)))")
    # classify: isotropic fold lines (u^2+v^2 = 0)
    k = n - 2
    iso = count(s -> any(abs(s[3j+1]^2 + s[3j+2]^2) < 1e-8 for j in 0:k-1), sols)
    println("   solutions with an isotropic fold line: $iso")
end
