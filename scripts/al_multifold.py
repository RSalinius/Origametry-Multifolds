"""Reproduce and check the Alperin-Lang (n-2)-fold for solving degree-n equations (task (a)).

For each test polynomial f of degree n:
  1. builds the system  AL6a + (AL1, AL10) x (n-3) + AL6b  in the n-2 unknown fold lines
     and checks #equations = 2(n-2) = #degrees of freedom;
  2. checks that the fold lines read off the Lill bullet path of each real root satisfy every
     equation exactly and that the Jacobian has full rank there (isolated, regular solutions);
  3. eliminates exactly: AL6a is parametrised by the foot t of O on F_1 (a point of l_1); each
     pair (AL1, AL10) then determines F_{j+1} from F_j uniquely (perpendicular through
     F_j cap l_{j+1}), so the whole system reduces to the univariate AL6b condition R(t) = 0.
     We factor R and compare with f(-t/c0).
Output: table on stdout and scripts/data/al_multifold.json.
Usage:  python al_multifold.py
"""
from __future__ import annotations

import json
import os
import random

import sympy as sp

import lill

HERE = os.path.dirname(os.path.abspath(__file__))


def poly_from_roots(roots, lead=1):
    x = sp.Symbol("x")
    return [sp.Rational(a) for a in sp.Poly(lead * sp.prod([x - r for r in roots]), x).all_coeffs()]


def random_chart_system(c, seed=0):
    """Affine chart: each line F_j = (u_j, v_j, w_j) with a random normalisation alpha.F_j = 1."""
    n = len(c) - 1
    k = n - 2
    rng = random.Random(seed)
    F = [sp.symbols(f"u{j+1} v{j+1} w{j+1}") for j in range(k)]
    eqs = lill.multifold_system(c, F)
    norms = []
    alphas = []
    for j in range(k):
        a = [sp.Integer(rng.randint(1, 9)) for _ in range(3)]
        alphas.append(a)
        norms.append(sum(ai * fi for ai, fi in zip(a, F[j])) - 1)
    return F, eqs, norms, alphas


def check_roots(c, roots, seed=0):
    F, eqs, norms, alphas = random_chart_system(c, seed)
    allvars = [s for Fj in F for s in Fj]
    polys = [e for _, e in eqs] + norms
    J = sp.Matrix(polys).jacobian(allvars)
    out = []
    for r in roots:
        lines = lill.folds_from_root(c, sp.Rational(r))
        sub = {}
        for Fj, Lj, a in zip(F, lines, alphas):
            s = sum(ai * li for ai, li in zip(a, Lj))
            for sym, li in zip(Fj, Lj):
                sub[sym] = li / s
        res = [sp.simplify(p.subs(sub)) for p in polys]
        rank = J.subs(sub).rank()
        out.append({"root": str(r), "all_eqs_zero": all(v == 0 for v in res), "jac_rank": int(rank),
                    "n_vars": len(allvars)})
    return out


def eliminate(c):
    """Exact elimination along the chain; returns (R(t) factor list, f(-t/c0))."""
    n = len(c) - 1
    k = n - 2
    t = sp.Symbol("t")
    P, d, ell, T = lill.turtle(c)
    L1, L2 = lill.directrices(c)
    O = P[0]
    Fs = lill.chain_folds(c, t)
    # sanity: AL6a holds identically on F_1, AL1/AL10 identically along the chain
    assert sp.simplify(lill.al6_eq(Fs[0], O, L1)) == 0
    for j in range(k - 1):
        assert sp.simplify(lill.al1_eq(Fs[j], Fs[j + 1])) == 0
        assert sp.simplify(lill.al10_eq(Fs[j], Fs[j + 1], ell[j + 2])) == 0
    R = sp.together(lill.al6_eq(Fs[-1], T, L2))
    num, den = sp.fraction(R)
    x = sp.Symbol("x")
    f_t = sp.expand(sum(ck * (-t / c[0]) ** (n - i) for i, ck in enumerate(c)) * c[0] ** n)
    return sp.factor_list(sp.expand(num)), sp.factor_list(sp.expand(den)), sp.factor_list(f_t)


def zero_bullet_segments(c, roots):
    """Roots whose bullet path has a zero-length segment (some Horner value b_j = 0, 1 <= j < n)."""
    return [str(r) for r in roots if any(b == 0 for b in lill.horner(c, sp.Rational(r))[1:-1])]


def main():
    rng = random.Random(1)
    report = []
    cases = {
        3: [2, -1, sp.Rational(1, 2)],
        4: [1, -2, 3, sp.Rational(-1, 3)],
        5: [1, -1, 2, -3, sp.Rational(1, 2)],
        6: [1, 2, -1, -2, 3, sp.Rational(-3, 2)],
        7: [1, -2, 4, 3, -1, 2, sp.Rational(-1, 2)],
        8: [1, 5, -2, 2, -3, 4, sp.Rational(1, 3), -1],
    }
    for n in range(3, 9):
        roots = cases[n]
        c = poly_from_roots(roots, lead=2 if n % 2 else 1)
        F, eqs, norms, _ = random_chart_system(c)
        n_eq = len(eqs)
        dof = 2 * (n - 2)
        rc = check_roots(c, roots)
        num_f, den_f, f_t = eliminate(c)
        num_desc = [(str(sp.factor(fac)), int(m), int(sp.degree(fac, sp.Symbol("t")))) for fac, m in num_f[1]]
        den_desc = [(str(sp.factor(fac)), int(m)) for fac, m in den_f[1]]
        # degree of the genuine factor (roots of f) vs extraneous factors
        t = sp.Symbol("t")
        num_poly = sp.Poly(sp.prod([fac**m for fac, m in num_f[1]]) * num_f[0], t)
        f_poly = sp.Poly(sp.prod([fac**m for fac, m in f_t[1]]) * f_t[0], t)
        q, r = sp.div(num_poly, f_poly)
        extra = sp.factor(q.as_expr())
        row = {
            "n": n, "folds": n - 2, "coeffs": [str(a) for a in c], "equations": n_eq, "dof": dof,
            "eq_labels": [lab for lab, _ in eqs], "root_checks": rc,
            "R_num_degree": int(num_poly.degree()), "f_divides_R": r.is_zero,
            "extraneous_factor": str(extra), "R_den_factors": den_desc,
            "roots_with_zero_bullet_segment": zero_bullet_segments(c, roots),
        }
        report.append(row)
        ok = all(x["all_eqs_zero"] and x["jac_rank"] == x["n_vars"] for x in rc)
        print(f"n={n}: folds={n-2}, equations={n_eq} (dof {dof}), roots verified+regular: {ok}, "
              f"deg R={num_poly.degree()}, f | R: {r.is_zero}, R/f = {extra}, "
              f"zero bullet segment at roots {zero_bullet_segments(c, roots)}")
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    with open(os.path.join(HERE, "data", "al_multifold.json"), "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)


if __name__ == "__main__":
    main()
