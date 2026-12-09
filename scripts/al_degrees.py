"""Degrees of the alignment equations of Alperin-Lang (lower bound R2: the constant delta).

Coordinates as in Alperin-Lang: a line (X, Y) is {x X + y Y + 1 = 0} (lines not through the
origin; the origin can be moved off the finitely many fold lines of a step by a rational
translation).  Folds F_a = (Xa, Ya), F_b = (Xb, Yb); data points/lines generic (random rationals).
Reflection in F = (X, Y): rho(p) = p - 2 (n.p + 1) n / |n|^2, n = (X, Y).
For each alignment we clear denominators, remove the content (gcd of the polynomial with its
data-free factors that are powers of |n|^2 are NOT removed unless they divide), and report the total
degree in the fold coordinates of each resulting equation.  Clearing denominators keeps every
regular solution with |n_a|^2 |n_b|^2 != 0 a regular isolated solution.
Usage: python al_degrees.py
"""
import random
import sympy as sp

Xa, Ya, Xb, Yb = sp.symbols("Xa Ya Xb Yb")
na, nb = sp.Matrix([Xa, Ya]), sp.Matrix([Xb, Yb])
FOLD = [Xa, Ya, Xb, Yb]
rng = random.Random(3)


def r():
    return sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 5))


def pt():
    return sp.Matrix([r(), r()])


def ln():
    return sp.Matrix([r(), r()])


def refl(p, n):
    return p - 2 * (n.dot(p) + 1) / n.dot(n) * n


def on(p, L):
    return L.dot(p) + 1


def image_line(L, n):
    """AL-coordinates (as a homogeneous triple) of the image of line L under reflection in n:
    q on image  <=>  L . rho(q) + 1 = 0, which is affine in q."""
    q1, q2 = sp.symbols("q1 q2")
    e = sp.numer(sp.together(on(refl(sp.Matrix([q1, q2]), n), L)))
    e = sp.expand(e)
    return (e.coeff(q1, 1).subs(q2, 0), e.coeff(q2, 1).subs(q1, 0), e.subs({q1: 0, q2: 0}))


def meet(L1, L2):
    """Intersection of x L1x + y L1y + 1 = 0 and x L2x + y L2y + 1 = 0."""
    d = L1[0] * L2[1] - L1[1] * L2[0]
    return sp.Matrix([(L2[1] - L1[1]) / -d * -1, (L1[0] - L2[0]) / -d * -1]) if False else \
        sp.Matrix([(-L2[1] + L1[1]) / d, (-L1[0] + L2[0]) / d])


def equal_lines(t1, t2):
    """Homogeneous triples t1 = (a, b, c), t2 = (d, e, f) define the same line: 2 equations."""
    return [t1[0] * t2[2] - t2[0] * t1[2], t1[1] * t2[2] - t2[1] * t1[2]]


def deg(e):
    num = sp.factor_terms(sp.expand(sp.numer(sp.together(e))))
    P = sp.Poly(num, *FOLD)
    # remove numerical/data-only content
    c = P.content()
    P = sp.Poly(sp.cancel(P.as_expr() / c), *FOLD)
    # remove factors that are pure powers of |n|^2 introduced by clearing (not genuine)
    expr = P.as_expr()
    for nn in (Xa**2 + Ya**2, Xb**2 + Yb**2):
        while sp.rem(sp.Poly(expr, *FOLD), sp.Poly(nn, *FOLD)).is_zero:
            expr = sp.quo(sp.Poly(expr, *FOLD), sp.Poly(nn, *FOLD)).as_expr()
    return sp.Poly(expr, *FOLD).total_degree()


def main():
    P, P2, L, L1, L2 = pt(), pt(), ln(), ln(), ln()
    rows = {
        # one-fold alignments (fold a only)
        "A1 rho_a(P) = P2 (O2)": [(refl(P, na) - P2)[0], (refl(P, na) - P2)[1]],
        "A2 rho_a(L1) = L2 (O3)": equal_lines(image_line(L1, na), (L2[0], L2[1], 1)),
        "A3 rho_a(P) on L": [on(refl(P, na), L)],
        "A4 F_a through P": [on(P, na)],
        "A5 F_a perp L (and A2-type)": [na.dot(L)],
        # two-fold alignments
        "AL1 F_a perp F_b": [na.dot(nb)],
        "AL2 F_a perp L": [na.dot(L)],
        "AL3 F_a through P": [on(P, na)],
        "AL4 rho_a(L) = F_b": equal_lines(image_line(L, na), (Xb, Yb, 1)),
        "AL5 rho_a(P) on F_b": [on(refl(P, na), nb)],
        "AL6 rho_a(P) on L": [on(refl(P, na), L)],
        "AL7 rho_a(P) on rho_b(L)": [on(refl(refl(P, na), nb), L)],
        "AL8 rho_a(P) = rho_b(P2)": [(refl(P, na) - refl(P2, nb))[0], (refl(P, na) - refl(P2, nb))[1]],
        "AL9 rho_a(L1) = rho_b(L2)": equal_lines(image_line(L1, na), image_line(L2, nb)),
        "AL10 rho_b(F_a cap L1) on L2": [on(refl(meet(na, L1), nb), L2)],
    }
    worst = 0
    for name, eqs in rows.items():
        ds = [deg(e) for e in eqs]
        worst = max([worst] + ds)
        print(f"{name:34s} equations: {len(eqs)}  total degrees: {ds}")
    print("delta (max total degree) =", worst)


if __name__ == "__main__":
    main()
