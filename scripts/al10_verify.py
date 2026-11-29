"""End-to-end check of the AL1 + general-AL10 k-fold (al10_chain.py) for given polynomials.

For f of degree <= 2k+1 with known rational roots:
  1. solve the LINEAR system  coefficients(E) = lambda * coefficients(f)  for the offset data
     (directions of the data lines are fixed random rationals) -> rational data;
  2. for each root x0, solve the linear conditions for w_1..w_k -> the k fold lines (rational);
  3. verify every alignment with an independent geometric implementation (lill.py: homogeneous
     lines, reflections, intersections), exactly; check consecutive folds perpendicular;
  4. Jacobian of the full system in all 3k homogeneous line coordinates (random affine chart):
     rank 3k at each solution => isolated regular solution of the k-fold axiom.
Usage: python al10_verify.py
"""
import random
import sympy as sp
import lill
import al10_chain as ac

x = ac.x


def construct(fc, k, seed=0, variant="plain"):
    rng = random.Random(seed)
    E, syms, objs = ac.build(k, rng, variant, return_objects=True)
    lam = sp.Symbol("lam")
    N = 2 * k + 1
    fpad = [sp.Integer(0)] * (N + 1 - len(fc)) + list(fc)  # coefficients x^N..x^0
    Ep = sp.Poly(E, x)
    Ec = [Ep.coeff_monomial(x ** (N - i)) for i in range(N + 1)]
    eqs = [Ec[i] - lam * fpad[i] for i in range(N + 1)]
    # E is homogeneous linear in the offset data, so the solutions form a linear space; pick a
    # well-scaled point: free unknowns set to small random integers (keeps HC well conditioned).
    sol = sp.solve(eqs, syms + [lam], dict=True)
    assert sol, "linear system for the data has no solution"
    rr = random.Random(seed + 7)
    free = {s: sp.Integer(rr.choice([-3, -2, -1, 1, 2, 3])) for s in syms + [lam] if s not in sol[0]}
    sub = {s: sp.sympify(sol[0].get(s, free.get(s))).subs(free) for s in syms}
    lamv = sp.sympify(sol[0].get(lam, free.get(lam))).subs(free)
    assert lamv != 0
    return E, syms, objs, sub


def lines_at(objs, sub, x0):
    W = objs["W"]
    lin = [sp.expand(e.subs(sub).subs(x, x0)) for e in objs["lin"]]
    s = sp.solve(lin, W, dict=True)
    assert len(s) == 1 and all(w in s[0] for w in W), "fold offsets not unique"
    k = len(W)
    return [tuple(list(ac.normal(j).subs(x, x0)) + [s[0][W[j]]]) for j in range(k)]


def hline(n, w):
    return (n[0], n[1], w)


def check(objs, sub, F):
    k = len(F)
    ok = True
    Oh, nH, wH = objs["head"]
    Oh = tuple(c.subs(sub) for c in Oh)
    ok &= lill.on_line(lill.reflect(Oh, F[0]), hline(nH, sp.sympify(wH).subs(sub))) == 0  # AL6 head
    for (a, b, nL, wL, nM, wM) in objs["steps"]:
        L = hline(nL, sp.sympify(wL).subs(sub)); M = hline(nM, sp.sympify(wM).subs(sub))
        ok &= lill.al1_eq(F[a], F[b]) == 0                                              # AL1
        Pt = lill.meet(F[a], L)
        ok &= sp.simplify(lill.on_line(lill.reflect(Pt, F[b]), M)) == 0                # AL10
    Ot, nT, wT = objs["tail"]
    Ot = tuple(c.subs(sub) for c in Ot)
    ok &= lill.on_line(lill.reflect(Ot, F[-1]), hline(nT, sp.sympify(wT).subs(sub))) == 0  # AL6 tail
    return bool(ok)


def full_system_rank(objs, sub, F, seed=3):
    """Rank of the Jacobian of the 2k alignment equations + k chart equations in 3k line coords."""
    k = len(F)
    rng = random.Random(seed)
    U = [sp.symbols(f"u{j} v{j} t{j}") for j in range(k)]
    eqs = []
    Oh, nH, wH = objs["head"]; Oh = tuple(c.subs(sub) for c in Oh)
    eqs.append(lill.al6_eq(U[0], Oh, hline(nH, sp.sympify(wH).subs(sub))))
    for (a, b, nL, wL, nM, wM) in objs["steps"]:
        L = hline(nL, sp.sympify(wL).subs(sub)); M = hline(nM, sp.sympify(wM).subs(sub))
        eqs.append(lill.al1_eq(U[a], U[b]))
        Pt = lill.meet(U[a], L)
        eqs.append(sp.numer(sp.together(lill.on_line(lill.reflect(Pt, U[b]), M))))
    Ot, nT, wT = objs["tail"]; Ot = tuple(c.subs(sub) for c in Ot)
    eqs.append(lill.al6_eq(U[-1], Ot, hline(nT, sp.sympify(wT).subs(sub))))
    point = {}
    for j in range(k):
        a = [rng.randint(1, 9) for _ in range(3)]
        sc = sum(ai * fi for ai, fi in zip(a, F[j]))
        eqs.append(sum(ai * ui for ai, ui in zip(a, U[j])) - 1)
        for ui, fi in zip(U[j], F[j]):
            point[ui] = fi / sc
    allv = [u for Uj in U for u in Uj]
    res = [sp.simplify(e.subs(point)) for e in eqs]
    J = sp.Matrix(eqs).jacobian(allv).subs(point)
    return all(r == 0 for r in res), J.rank(), len(allv)


def main():
    cases = [
        (2, [1, -2, 3, sp.Rational(1, 2), -1]),                      # quintic, 2 folds
        (3, [1, -1, 2, -3, sp.Rational(1, 2), 4, sp.Rational(-2, 3)]),  # degree 7, 3 folds
        (3, [2, -1, 3, sp.Rational(-1, 2), 5, 1]),                    # degree 6 with 3 folds
        (4, [1, 2, -3, sp.Rational(1, 3), -1, 3, sp.Rational(-5, 2), 4, -2]),  # degree 9, 4 folds
    ]
    for k, roots in cases:
        fc = [sp.Rational(c) for c in sp.Poly(sp.prod([x - r for r in roots]), x).all_coeffs()]
        E, syms, objs, sub = construct(fc, k, seed=k)
        Ef = sp.Poly(E.subs(sub), x)
        fpoly = sp.Poly(sp.prod([x - r for r in roots]), x)
        assert sp.div(Ef, fpoly)[1].is_zero and Ef.degree() <= 2 * k + 1
        allok = True
        ranks = []
        for r in roots:
            F = lines_at(objs, sub, sp.Rational(r))
            allok &= check(objs, sub, F)
            z, rk, nv = full_system_rank(objs, sub, F)
            allok &= z
            ranks.append(rk == nv)
        print(f"k={k} folds, degree {len(roots)}: E(data) = f: True; all alignments exact at every root: {allok}; "
              f"full-system Jacobian regular at every root: {all(ranks)}")


if __name__ == "__main__":
    main()
