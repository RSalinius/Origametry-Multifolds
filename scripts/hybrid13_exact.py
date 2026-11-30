"""Exact port of hc/hybrid13_fibre.jl (`elim`) and rank checks for the inversion of the 3-fold hybrid.

elim(t; o1, a, l1, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD): head focus (o1, 0), vertex tangent
y = a; L = (l1, l2, 1), M = (m1, m2, 1), directrix normal (d1, 1), offset wD.  E = s(t) g(t) with
s = (t - o1)^2 + a^2.  We compute, at a random rational point, the exact rank of the tangent vectors
of g (modulo g) w.r.t. each unknown, to compare with HomotopyContinuation's numerical Jacobian.
Usage: python hybrid13_exact.py
"""
import random
import sympy as sp

t, eps = sp.Symbol("t"), sp.Symbol("eps")
NAMES = ["o1", "a", "l1", "l2", "m1", "m2", "m3", "q1", "q2", "s1", "s2", "T1", "T2", "d1", "d2", "wD"]


def elim(v):
    o1, a = v["o1"], v["a"]
    nn = (t - o1) ** 2 + a**2
    nF = (t - o1, a); wF = -((t - o1) * t + a * a)
    sF = nF[0] * v["q1"] + nF[1] * v["q2"] + wF
    Qx = v["q1"] * nn - 2 * sF * nF[0]; Qy = v["q2"] * nn - 2 * sF * nF[1]
    n2 = (Qx - v["s1"] * nn, Qy - v["s2"] * nn); mid = (Qx + v["s1"] * nn, Qy + v["s2"] * nn)
    F2 = (2 * nn * n2[0], 2 * nn * n2[1], -(n2[0] * mid[0] + n2[1] * mid[1]))
    n3 = (-n2[1], n2[0])
    d1, d2 = v["d1"], v.get("d2", 1)
    k = d1 * n3[0] + d2 * n3[1]
    nn3 = n3[0] ** 2 + n3[1] ** 2
    cnum = nn3 * (d1 * v["T1"] + d2 * v["T2"] + v["wD"]) - 2 * (n3[0] * v["T1"] + n3[1] * v["T2"]) * k
    L = (v["l1"], v["l2"], v.get("l3", 1)); M = (v["m1"], v["m2"], v.get("m3", 1))
    X = (F2[1] * L[2] - F2[2] * L[1], F2[2] * L[0] - F2[0] * L[2], F2[0] * L[1] - F2[1] * L[0])
    ns = (n3[0] * X[0] + n3[1] * X[1]) * 2 * k + cnum * X[2]
    Xp = (X[0] * nn3 * 2 * k - 2 * ns * n3[0], X[1] * nn3 * 2 * k - 2 * ns * n3[1], X[2] * nn3 * 2 * k)
    return sp.expand(M[0] * Xp[0] + M[1] * Xp[1] + M[2] * Xp[2])


def tangents(base, names):
    E = elim(base)
    fl = sp.factor_list(E)
    g = max(fl[1], key=lambda fm: sp.degree(fm[0], t))[0]
    s = sp.cancel(E / g)
    dg, ds = int(sp.degree(g, t)), int(sp.degree(s, t))
    vec = [sp.Poly(g, t).coeff_monomial(t**i) for i in range(dg + 1)]
    rows = {"g": vec}
    for n in names:
        v = dict(base); v[n] = base[n] + eps
        Ep = sp.expand(sp.diff(elim(v), eps).subs(eps, 0))
        A_ = sp.symbols(f"a0:{ds+1}"); B_ = sp.symbols(f"b0:{dg+1}")
        A = sum(c * t**j for j, c in enumerate(A_)); B = sum(c * t**j for j, c in enumerate(B_))
        sol = sp.solve(sp.Poly(sp.expand(A * g + B * s - Ep), t).all_coeffs(), list(A_) + list(B_), dict=True)[0]
        fr = {c: 0 for c in list(A_) + list(B_) if c not in sol}
        rows[n] = [sp.sympify(sol.get(c, c)).subs(fr) for c in B_]
    return dg, ds, [int(f[1]) for f in fl[1]], [int(sp.degree(f[0], t)) for f in fl[1]], rows


def main():
    rng = random.Random(4)
    base = {n: sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 3)) for n in NAMES}
    base["d2"] = 1; base["m3"] = 1
    names = ["o1", "a", "l1", "l2", "m1", "m2", "q1", "q2", "s1", "s2", "T1", "T2", "d1", "wD"]
    dg, ds, mult, degs, R = tangents(base, names)
    print("factor degrees", degs, "mult", mult, " genuine", dg, "spurious", ds)
    rk = lambda ks: sp.Matrix([R["g"]] + [R[k] for k in ks]).rank()
    print("all 14 unknowns (incl. l1, d1): rank", rk(names), "of", dg + 1)
    print("Julia slice l1 fixed:", rk([n for n in names if n != "l1"]))
    print("Julia slice d1 fixed:", rk([n for n in names if n != "d1"]))
    M = sp.Matrix([R["g"]] + [R[k] for k in names])
    for v in M.T.nullspace():
        print("kernel:", {lab: sp.nsimplify(c) for lab, c in zip(["g"] + names, v) if c != 0})


if __name__ == "__main__":
    main()
