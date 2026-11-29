# Diagnose the start pair of hybrid13_fibre.jl: residual and Jacobian rank at x0.
include(joinpath(@__DIR__, "hybrid13_fibre_setup.jl"))
println("start residual: ", norm(F(x0, p0)))
J = jacobian(InterpretedSystem(F), x0, p0)
sv = svdvals(J)
println("singular values (smallest 4): ", sv[end-3:end], "  largest: ", sv[1])
