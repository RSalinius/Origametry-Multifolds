# All complex solutions of the full AL1+AL10 k-fold systems (polyhedral homotopy).
using HomotopyContinuation
for k in (2, 3)
    include(joinpath(@__DIR__, "al10_system_k$(k).jl"))
    vs = [Variable(Symbol(s)) for s in vars_str]
    env = Dict(Symbol(s) => v for (s, v) in zip(vars_str, vs))
    ex(s) = eval(:(let $([:($(kk) = $(v)) for (kk, v) in env]...); $(Meta.parse(s)); end))
    F = System([ex(s) for s in eqs_str]; variables = vs)
    res = solve(F; show_progress = false)
    println("k=$k: finite nonsingular = $(nnonsingular(res)), singular = $(nsingular(res)), real nonsingular = $(length(real_solutions(res; only_nonsingular=true))), paths = $(length(path_results(res)))")
    for r in path_results(res)
        if is_singular(r) && is_finite(r)
            s = solution(r)
            println("   singular: mult=$(multiplicity(r)) |u,v| per fold = ", [round(abs(s[3j+1])+abs(s[3j+2]); sigdigits=3) for j in 0:k-1], " iso = ", [round(abs(s[3j+1]^2+s[3j+2]^2); sigdigits=3) for j in 0:k-1])
            break
        end
    end
end
# root check: fold 1 has normal proportional to (x, 1), so x = u0/v0 at every endpoint
for k in (2, 3)
    include(joinpath(@__DIR__, "al10_system_k$(k).jl"))
    vs = [Variable(Symbol(s)) for s in vars_str]
    env = Dict(Symbol(s) => v for (s, v) in zip(vars_str, vs))
    ex(s) = eval(:(let $([:($(kk) = $(v)) for (kk, v) in env]...); $(Meta.parse(s)); end))
    F = System([ex(s) for s in eqs_str]; variables = vs)
    res = solve(F; show_progress = false)
    xs = [solution(r)[1] / solution(r)[2] for r in path_results(res) if is_finite(r)]
    println("k=$k endpoints x = u0/v0: ", sort(round.(real.(xs); digits = 6)), "  max|imag| = ", maximum(abs.(imag.(xs))))
    println("   condition numbers: ", [round(r.condition_jacobian; sigdigits = 2) for r in path_results(res) if is_finite(r)])
end
