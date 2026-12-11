"""Explicit 3-fold solution of the septic x^7 - x - 1 = 0 (Galois group S_7) by the R4 construction.

Creases F_1, F_2, F_3 with normals n_1 = (x, 1), n_2 = (-1, x), n_3 = (-x, -1) (so F_1 perp F_2 perp F_3,
AL1). Directions as in the Lean theorem `R4_explicit`: H normal (1,-2), L_j normal (-1,2),
M_j normal (2,1), T normal (1,1). Unknown data: points O_h, O_t and the offsets of H, L_1, M_1, L_2,
M_2, T. The eliminant E is linear in them; we solve E = lambda f, choose the free data to be simple,
and check every alignment at the real root numerically (60 digits) and the eliminant exactly.
Usage: python r4_example_septic.py
"""
import sympy as sp

x = sp.Symbol("x")
W = sp.symbols("w1:4")
oh1, oh2, wH, wL1, wM1, wL2, wM2, ot1, ot2, wT = sp.symbols("oh1 oh2 wH wL1 wM1 wL2 wM2 ot1 ot2 wT")
DATA = [oh1, oh2, wH, wL1, wM1, wL2, wM2, ot1, ot2, wT]


def refl(P, n, c):
    return P - 2 * (n.dot(P) + c) / n.dot(n) * n


def meet(n1, a, n2, b):
    d = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / d, (n2[0] * a - n1[0] * b) / d])


N = [sp.Matrix([x, 1]), sp.Matrix([-1, x]), sp.Matrix([-x, -1])]
nH, nL, nM, nT = sp.Matrix([1, -2]), sp.Matrix([-1, 2]), sp.Matrix([2, 1]), sp.Matrix([1, 1])


def conditions(data):
    oh1_, oh2_, wH_, wL1_, wM1_, wL2_, wM2_, ot1_, ot2_, wT_ = data
    Oh, Ot = sp.Matrix([oh1_, oh2_]), sp.Matrix([ot1_, ot2_])
    return [nH.dot(refl(Oh, N[0], W[0])) + wH_,                                     # AL6 head
            nM.dot(refl(meet(N[0], W[0], nL, wL1_), N[1], W[1])) + wM1_,            # AL1 + AL10
            nM.dot(refl(meet(N[1], W[1], nL, wL2_), N[2], W[2])) + wM2_,            # AL1 + AL10
            nT.dot(refl(Ot, N[2], W[2])) + wT_]                                     # AL6 tail


def main():
    f = x**7 - x - 1
    lin = [sp.expand(sp.numer(sp.together(c))) for c in conditions(DATA)]
    M = sp.Matrix([[sp.diff(e, w) for w in W] + [e.subs({w: 0 for w in W})] for e in lin])
    E = sp.expand(M.det(method="berkowitz"))
    lam = sp.Symbol("lam")
    sol = sp.solve(sp.Poly(E - lam * f, x).all_coeffs(), DATA + [lam], dict=True)[0]
    free = [s for s in DATA + [lam] if s not in sol]
    # simple values for the free unknowns (keep lam != 0)
    import itertools
    best = None
    others = [s for s in free if s != lam]
    for combo in itertools.product(range(-6, 7), repeat=len(others)):
        ch = dict(zip(others, combo))
        v0 = {s: sp.sympify(sol.get(s, s)).subs(ch) for s in DATA + [lam]}
        lam0 = v0[lam] if lam not in free else None
        if lam in free:
            # data are linear homogeneous in (data, lam): scale so that all data are integers
            v1 = {s: sp.sympify(sol.get(s, s)).subs(ch).subs(lam, 1) for s in DATA}
            den = sp.ilcm(*[sp.fraction(sp.nsimplify(v))[1] for v in v1.values()])
            ch2 = dict(ch); ch2[lam] = den
            v0 = {s: sp.nsimplify(sp.sympify(sol.get(s, s)).subs(ch2)) for s in DATA}
            v0[lam] = den
        h = max(abs(sp.nsimplify(v)) for v in v0.values())
        if all(sp.nsimplify(v).is_integer for v in v0.values()) and v0[lam] != 0 and (best is None or h < best[0]):
            best = (h, ch, v0)
    choice = best[1]
    vals = {s: best[2][s] for s in DATA}
    lamv = best[2][lam]
    print("free unknowns set:", choice)
    print("data:", vals, " lambda =", lamv)
    Ef = sp.factor(E.subs(vals))
    print("eliminant E =", Ef)
    # numeric check at the real root
    r = sp.real_roots(f)[0].evalf(80)
    conds = [c.subs(vals) for c in conditions(DATA)]
    linv = [sp.expand(sp.numer(sp.together(c))) for c in conds]
    ws = sp.solve([e.subs(x, r) for e in linv[:3]], W, dict=True)[0]
    res = [sp.N(c.subs(x, r).subs(ws), 60) for c in conds]
    print("real root x0 =", sp.N(r, 20))
    print("offsets w =", [sp.N(ws[w], 15) for w in W])
    print("alignment residuals at x0:", [sp.N(v, 5) for v in res])


if __name__ == "__main__":
    main()
