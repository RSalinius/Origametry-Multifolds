# Print all solutions (incl. singular) of the exported systems to identify the extra singular one.
using HomotopyContinuation, LinearAlgebra
for n in (5, 6, 7)
    include(joinpath(@__DIR__, "al_system_n$(n).jl"))
    vs = [Variable(Symbol(s)) for s in vars_str]
    env = Dict(Symbol(s) => v for (s, v) in zip(vars_str, vs))
    ex(s) = eval(:(let $([:($(k) = $(v)) for (k, v) in env]...); $(Meta.parse(s)); end))
    F = System([ex(s) for s in eqs_str]; variables = vs)
    res = solve(F; show_progress = false)
    println("n=$n")
    for r in path_results(res)
        is_finite(r) || continue
        s = solution(r)
        # F_1 = (u1,v1,w1): slope-type invariant -u1/v1 and normalised w
        println("  ", is_singular(r) ? "SING " : "reg  ", " mult=", multiplicity(r), "  F1=(", round.(real.(s[1:3] ./ s[2]); digits=5), ")  maxim=", round(maximum(abs.(imag.(s))); sigdigits=2))
    end
end
