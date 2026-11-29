"""Degree bound for the linear framework: every row has x-degree <= 2.

Directions: fold normals LINEAR in x (class A n=(x,1); any class obtained by a fixed rotation,
n = R_phi (x,1), which is what AL1 (phi = 90 deg) and the direction part of AL9 produce; constant
normals from AL2).  For each alignment row (single-fold AL3, AL6; coupling AL5, AL7, AL8, AL10 in both
orders; offset parts of AL4, AL9) we clear denominators, divide by the gcd of the row and report the
maximal x-degree of its entries (coefficients of w_a, w_b and the free part).  If all rows have degree
<= 2, then E = det of a (k+1) x (k+1) matrix has degree <= 2(k+1): k folds solve at most degree
2k+2 in this framework.
Usage: python rows_degree_bound.py
"""
import random
import sympy as sp

x = sp.Symbol("x")
wa, wb = sp.symbols("wa wb")
rng = random.Random(8)


def r():
    return sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 4))


def rot(c, s, n):
    return sp.Matrix([c * n[0] - s * n[1], s * n[0] + c * n[1]])


def refl_pt(Q, n, w):
    return Q - 2 * (n.dot(Q) + w) / n.dot(n) * n


def meet(n1, a, n2, b):
    det = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / det, (n2[0] * a - n1[0] * b) / det])


def refl_line(nl, wl, n, w):
    """Image of the line nl.X + wl = 0 under the reflection in n.X + w = 0, as (normal, offset)."""
    nn = n.dot(n)
    n2 = nl * nn - 2 * nl.dot(n) * n
    w2 = wl * nn - 2 * nl.dot(n) * w
    return n2, w2


def rowdeg(expr):
    num = sp.expand(sp.numer(sp.together(expr)))
    if num == 0:
        return None
    g = sp.Poly(num, wa, wb, *SYMS)
    cs = g.coeffs()
    gg = cs[0]
    for c in cs[1:]:
        gg = sp.gcd(gg, c)
    return max(sp.degree(sp.cancel(c / gg), x) for c in cs)


P = sp.Matrix(sp.symbols("p1 p2")); P2 = sp.Matrix(sp.symbols("q1 q2"))
wL, wM = sp.symbols("wL wM")
SYMS = list(P) + list(P2) + [wL, wM]
nL, nM = sp.Matrix([r(), r()]), sp.Matrix([r(), r()])
A = sp.Matrix([x, 1])
c1, s1 = sp.Rational(3, 5), sp.Rational(4, 5)     # generic fixed rotation (rational point on circle)
classes = {"perp": sp.Matrix([1, -x]), "par": A, "rot": rot(c1, s1, A), "const": sp.Matrix([r(), r()])}
worst = 0
for rel, nb in classes.items():
    na = A
    rows = {
        "AL3 F_a through P": na.dot(P) + wa,
        "AL6 rho_a(P) on L": nL.dot(refl_pt(P, na, wa)) + wL,
        "AL5 rho_a(P) on F_b": nb.dot(refl_pt(P, na, wa)) + wb,
        "AL5 rho_b(P) on F_a": na.dot(refl_pt(P, nb, wb)) + wa,
        "AL7 rho_a(P) on rho_b(L)": nL.dot(refl_pt(refl_pt(P, na, wa), nb, wb)) + wL,
        "AL7 rho_b(P) on rho_a(L)": nL.dot(refl_pt(refl_pt(P, nb, wb), na, wa)) + wL,
        "AL8 coord1": (refl_pt(P, na, wa) - refl_pt(P2, nb, wb))[0],
        "AL8 coord2": (refl_pt(P, na, wa) - refl_pt(P2, nb, wb))[1],
        "AL10 rho_b(F_a^L) on M": nM.dot(refl_pt(meet(na, wa, nL, wL), nb, wb)) + wM,
        "AL10 rho_a(F_b^L) on M": nM.dot(refl_pt(meet(nb, wb, nL, wL), na, wa)) + wM,
        "AL10 F_a^F_b on L": nL.dot(meet(na, wa, nb, wb)) + wL,
    }
    # offset parts of AL4 / AL9 (only meaningful when the direction part holds; we take the
    # offset equation along the common normal, i.e. the incidence of one point of the image line)
    n4, w4 = refl_line(nL, wL, na, wa)
    rows["AL4 offset: rho_a(L) = F_b (point of F_b on image)"] = n4.dot(meet(nb, wb, sp.Matrix([0, 1]), 0)) + w4
    n9a, w9a = refl_line(nL, wL, na, wa); n9b, w9b = refl_line(nM, wM, nb, wb)
    rows["AL9 offset: rho_a(L)=rho_b(M) (point test)"] = n9a.dot(meet(n9b, w9b, sp.Matrix([0, 1]), 0)) + w9a
    for name, e in rows.items():
        d = rowdeg(e)
        if d is not None:
            worst = max(worst, d)
        print(f"{rel:5s} {name:50s} row degree {d}")
print("MAX ROW DEGREE:", worst)
