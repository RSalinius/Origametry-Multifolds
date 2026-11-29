"""A1: chains of folds coupled by AL1 + general AL10 (L1 != L2) -- exact elimination and dominance.

Model.  Folds F_1..F_k with alternating normals n_j = (x, 1) (j odd), (1, -x) (j even): consecutive
folds are perpendicular (AL1) for every x, and the common slope parameter x is the only nonlinear
unknown.  Offsets w_j enter every alignment linearly once the directions are fixed:
  head    : AL6  reflection of O_h in F_1 lies on line H          (1 condition)
  step j  : AL1  F_j perp F_{j+1}                                  (1 condition, automatic)
            AL10 reflection in F_{j+1} of (F_j cap L_j) lies on M_j (1 condition, linear in w_j, w_{j+1})
            -- or the variant with the roles of F_j, F_{j+1} swapped ("swap")
  tail    : AL6  reflection of O_t in F_k lies on line T          (1 condition)
Total 1 + 2(k-1) + 1 = 2k conditions for 2k unknowns.  Solving the linear conditions for w_1..w_k
leaves one polynomial E(x) (the eliminant).

Dominance test: the offset data (offsets of H, T, L_j, M_j and the point coordinates) enter the
conditions linearly, so E's coefficients are polynomial in them; we compute the rank of the Jacobian
of  data -> coefficients of E  (directions of all data lines fixed at random rationals, offsets
symbolic, Jacobian evaluated at random points).  If, after removing fixed factors independent of
the offsets, E has degree N and the rank equals N + 1 (projective coefficient vector), then every
polynomial of degree N near a generic one is an E, i.e. the k-fold solves generic degree-N equations.

Usage:  python al10_chain.py [kmax]
"""
from __future__ import annotations

import json
import os
import random
import sys

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
x = sp.Symbol("x")


def normal(j):
    return sp.Matrix([x, 1]) if j % 2 == 0 else sp.Matrix([1, -x])


def refl_pt(Q, n, w):
    return Q - 2 * (n.dot(Q) + w) / n.dot(n) * n


def meet(n1, a, n2, b):
    """Intersection of n1.X + a = 0 and n2.X + b = 0 by Cramer's rule (no pivoting artefacts)."""
    det = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / det, (n2[0] * a - n1[0] * b) / det])


def build(k, rng, variant="plain", offsets_symbolic=True, return_objects=False):
    """Return (E, offset symbols) [, objects]: E = consistency determinant of the k+1 linear conditions
    in w_1..w_k (a polynomial in x, linear in the symbolic offset data)."""
    W = sp.symbols(f"w1:{k+1}")
    syms = []

    def rnd():
        return sp.Rational(rng.randint(-9, 9), rng.randint(1, 5)) or sp.Integer(1)

    def new_line(name):
        n = sp.Matrix([rnd(), rnd()])
        if offsets_symbolic:
            s = sp.Symbol(name)
            syms.append(s)
            return n, s
        return n, rnd()

    def new_point(name):
        if offsets_symbolic:
            a, b = sp.symbols(f"{name}_1 {name}_2")
            syms.extend([a, b])
            return sp.Matrix([a, b])
        return sp.Matrix([rnd(), rnd()])

    eqs = []
    objs = {"W": W, "steps": []}
    # head AL6
    Oh = new_point("Oh")
    nH, wH = new_line("wH")
    objs["head"] = (Oh, nH, wH)
    eqs.append(nH.dot(refl_pt(Oh, normal(0), W[0])) + wH)
    for j in range(k - 1):
        nL, wL = new_line(f"wL{j+1}")
        nM, wM = new_line(f"wM{j+1}")
        a, b = (j, j + 1) if (variant == "plain" or (variant == "alt" and j % 2 == 0)) else (j + 1, j)
        objs["steps"].append((a, b, nL, wL, nM, wM))
        Pt = meet(normal(a), W[a], nL, wL)
        eqs.append(nM.dot(refl_pt(Pt, normal(b), W[b])) + wM)
    Ot = new_point("Ot")
    nT, wT = new_line("wT")
    objs["tail"] = (Ot, nT, wT)
    eqs.append(nT.dot(refl_pt(Ot, normal(k - 1), W[k - 1])) + wT)
    # each eq is linear in W: clear denominators (depend on x only)
    lin = []
    objs["lin"] = lin
    for e in eqs:
        num = sp.numer(sp.together(e))
        lin.append(sp.expand(num))
    # system: k+1 linear equations in k unknowns W -> consistency determinant
    Mfull = sp.Matrix([[sp.diff(e, w) for w in W] + [e.subs({w: 0 for w in W})] for e in lin])
    E = sp.expand(Mfull.det(method="berkowitz"))
    if return_objects:
        return E, syms, objs
    return E, syms


def analyse(k, seed=0, variant="plain"):
    rng = random.Random(seed)
    E, syms = build(k, rng, variant)
    Ex = sp.Poly(E, x)
    # fixed factor: gcd of the coefficients w.r.t. the offset data (independent of data)
    coeffs_in_data = sp.Poly(E, *syms).coeffs()
    g = coeffs_in_data[0]
    for c in coeffs_in_data[1:]:
        g = sp.gcd(g, c)
        if g.is_number:
            break
    fixed = sp.factor(g)
    Eg = sp.cancel(E / g)
    Pg = sp.Poly(Eg, x)
    N = Pg.degree()
    cvec = Pg.all_coeffs()
    J = sp.Matrix([[sp.diff(c, s) for s in syms] for c in cvec])
    rr = random.Random(seed + 100)
    ranks = []
    for _ in range(2):
        sub = {s: sp.Rational(rr.randint(-50, 50), rr.randint(1, 7)) for s in syms}
        ranks.append(J.subs(sub).rank())
    return {"k": k, "variant": variant, "eliminant_degree_total": int(Ex.degree()),
            "fixed_factor": str(fixed), "genuine_degree": int(N), "n_data": len(syms),
            "jacobian_rank": max(ranks), "needed_rank_projective": int(N + 1)}


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    out = []
    for variant in ("plain", "swap", "alt"):
        for k in range(1, kmax + 1):
            r = analyse(k, seed=k, variant=variant)
            out.append(r)
            ok = r["jacobian_rank"] == r["needed_rank_projective"]
            print(f"{variant:5s} k={k}: genuine deg N={r['genuine_degree']} (total {r['eliminant_degree_total']}, "
                  f"fixed factor {r['fixed_factor']}), data {r['n_data']}, rank {r['jacobian_rank']} / "
                  f"{r['needed_rank_projective']} -> {'DOMINANT' if ok else 'not dominant'}"
                  f"   [Alperin-Lang with k folds: degree {k+2}]")
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    with open(os.path.join(HERE, "data", "al10_chain.json"), "w") as fh:
        json.dump(out, fh, indent=1)


if __name__ == "__main__":
    main()
