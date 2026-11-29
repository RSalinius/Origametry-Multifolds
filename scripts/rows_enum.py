"""Rate per fold in the linear framework: enumerate the coupling alignments ("rows").

Framework (R4): fold directions are fixed by the slope parameter x (classes A: n = (x, 1),
B: n = (1, -x); consecutive folds perpendicular by AL1, or parallel = same class), so every alignment
is linear in the fold offsets w_a, w_b and in the data offsets/points.  A coupling row reduces to
    D(x) w_b = Q(x) w_a + B(x; data)
after removing the common factor.  For a chain built from such rows, the generic degree gained per
fold is max(deg D, deg Q) (both enter the recursion N' = Q N + B Delta, Delta' = D Delta) and the new
free parameters are s = dim span_data B; the rate is min(growth, s) (more parameters than growth are
redundant; fewer break surjectivity).  We list all pairwise AL alignments that involve both folds
(AL5, AL7, AL8, AL10, both orders a/b, classes perp/parallel), data directions generic (random
rationals), offsets and points symbolic.
Usage: python rows_enum.py
"""
import random

import sympy as sp

x = sp.Symbol("x")
wa, wb = sp.symbols("wa wb")
NA, NB = sp.Matrix([x, 1]), sp.Matrix([1, -x])
rng = random.Random(5)


def r():
    return sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 4))


def refl_pt(Q, n, w):
    return Q - 2 * (n.dot(Q) + w) / n.dot(n) * n


def meet(n1, a, n2, b):
    det = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / det, (n2[0] * a - n1[0] * b) / det])


def refl_line_incidence(Q, nl, wl, n, w):
    """Q lies on the image of line (nl, wl) under reflection in (n, w)  <=>  refl(Q) on the line."""
    return nl.dot(refl_pt(Q, n, w)) + wl


def analyse(expr, data):
    num = sp.expand(sp.numer(sp.together(expr)))
    P = sp.Poly(num, wa, wb, *data)
    if any(sum(m[:2]) > 1 or (sum(m[:2]) == 1 and sum(m[2:]) > 0) for m in P.monoms()):
        return None  # not linear (products of offsets)
    cA, cB = sp.diff(num, wa), sp.diff(num, wb)
    free = sp.expand(num - cA * wa - cB * wb)
    g = sp.gcd(sp.gcd(cA, cB), free) if free != 0 else sp.gcd(cA, cB)
    cA, cB, free = sp.cancel(cA / g), sp.cancel(cB / g), sp.cancel(free / g)
    gens = [sp.diff(free, d) for d in data]
    deg = max([sp.degree(p, x) for p in gens if p != 0] + [0])
    rows = [[sp.Poly(p, x).coeff_monomial(x ** i) for i in range(deg + 1)] for p in gens]
    s = sp.Matrix(rows).rank() if rows else 0
    dD = sp.degree(cB, x) if cB != 0 else None
    dQ = sp.degree(cA, x) if cA != 0 else None
    return (int(dD) if dD is not None else None), (int(dQ) if dQ is not None else None), int(s), sp.factor(cB), sp.factor(cA)


def main():
    P = sp.Matrix(sp.symbols("p1 p2")); P2 = sp.Matrix(sp.symbols("q1 q2"))
    wL, wM = sp.symbols("wL wM")
    nL, nM = sp.Matrix([r(), r()]), sp.Matrix([r(), r()])
    print(f"{'row':42s} {'rel':5s} {'degD':>4s} {'degQ':>4s} {'s':>3s}  rate")
    for rel, (na, nb) in (("perp", (NA, NB)), ("par", (NA, NA))):
        rows = {
            "AL5  rho_a(P) on F_b": (nb.dot(refl_pt(P, na, wa)) + wb, list(P)),
            "AL5  rho_b(P) on F_a": (na.dot(refl_pt(P, nb, wb)) + wa, list(P)),
            "AL7  rho_a(P) on rho_b(L)": (refl_line_incidence(refl_pt(P, na, wa), nL, wL, nb, wb), list(P) + [wL]),
            "AL7  rho_b(P) on rho_a(L)": (refl_line_incidence(refl_pt(P, nb, wb), nL, wL, na, wa), list(P) + [wL]),
            "AL8  rho_a(P)=rho_b(Q), coord 1": ((refl_pt(P, na, wa) - refl_pt(P2, nb, wb))[0], list(P) + list(P2)),
            "AL8  rho_a(P)=rho_b(Q), coord 2": ((refl_pt(P, na, wa) - refl_pt(P2, nb, wb))[1], list(P) + list(P2)),
            "AL10 rho_b(F_a^L) on M": (nM.dot(refl_pt(meet(na, wa, nL, wL), nb, wb)) + wM, [wL, wM]),
            "AL10 rho_a(F_b^L) on M": (nM.dot(refl_pt(meet(nb, wb, nL, wL), na, wa)) + wM, [wL, wM]),
            "AL10 F_a^F_b on L (L1=L2)": (nL.dot(meet(na, wa, nb, wb)) + wL, [wL]) if rel == "perp" else (None, None),
        }
        for name, (e, data) in rows.items():
            if e is None:
                continue
            res = analyse(e, data)
            if res is None:
                print(f"{name:42s} {rel:5s}  nonlinear")
                continue
            dD, dQ, s, D, Q = res
            if dD is None or dQ is None:
                print(f"{name:42s} {rel:5s}  decoupled (D={D}, Q={Q}), s={s}")
                continue
            growth = max(dD, dQ)
            print(f"{name:42s} {rel:5s} {dD:4d} {dQ:4d} {s:3d}  {min(growth, s)}")


if __name__ == "__main__":
    main()
