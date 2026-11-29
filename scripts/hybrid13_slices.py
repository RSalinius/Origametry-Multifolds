"""Special slices of the 3-fold hybrid: degree of the genuine factor and tangent rank (dominance).
Uses hybrid13_structure.eliminant (head normalised: focus (0,0), vertex tangent y = 1, so the
spurious factor is t^2 + 1).  Affine reparametrisations of t (2 dims) are added to the tangent space
(they are constructible), as are scalings.  Usage: python hybrid13_slices.py
"""
import random
import sympy as sp
import hybrid13_structure as hs

t = hs.t
eps = sp.Symbol("eps")


def genuine(E):
    fl = sp.factor_list(E)
    g = max(fl[1], key=lambda fm: sp.degree(fm[0], t))[0]
    return g, sp.cancel(E / g)


def tangent_rank(fixed, seed=1):
    rng = random.Random(seed)
    free = [n for n in hs.NAMES if n not in fixed]
    base = {n: sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 3)) for n in hs.NAMES}
    base.update(fixed)
    E = hs.eliminant(base)
    g, s = genuine(E)
    dg, ds = int(sp.degree(g, t)), int(sp.degree(s, t))
    vec = lambda p: [sp.Poly(p, t).coeff_monomial(t**i) for i in range(dg + 1)]
    rows = [vec(g), vec(sp.expand(sp.diff(g, t))), vec(sp.expand(t * sp.diff(g, t)))]  # scale, shift, dilation
    for n in free:
        v = dict(base); v[n] = base[n] + eps
        Ep = sp.expand(sp.diff(hs.eliminant(v), eps).subs(eps, 0))
        a = sp.symbols(f"a0:{ds+1}"); b = sp.symbols(f"b0:{dg+1}")
        A = sum(c * t**j for j, c in enumerate(a)); B = sum(c * t**j for j, c in enumerate(b))
        sol = sp.solve(sp.Poly(sp.expand(A * g + B * s - Ep), t).all_coeffs(), list(a) + list(b), dict=True)
        fr = {c: 0 for c in list(a) + list(b) if c not in sol[0]}
        rows.append([sp.sympify(sol[0].get(c, c)).subs(fr) for c in b])
    return dg, ds, sp.Matrix(rows).rank(), len(free)


if __name__ == "__main__":
    slices = {
        "generic (all 15 data free)": {},
        "Q = focus (0,0)": {"q1": 0, "q2": 0},
        "S = focus (0,0)": {"s1": 0, "s2": 0},
        "Q = focus, S on x-axis": {"q1": 0, "q2": 0, "s2": 0},
    }
    for name, fx in slices.items():
        dg, ds, rk, nf = tangent_rank({k: sp.Integer(v) for k, v in fx.items()})
        print(f"{name:30s}: genuine degree {dg} (spurious {ds}), free data {nf}, tangent rank {rk} "
              f"(need {dg+1}) -> {'DOMINANT' if rk == dg + 1 else 'not dominant'}", flush=True)
