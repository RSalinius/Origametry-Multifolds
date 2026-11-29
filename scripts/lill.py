"""Lill's method and the Alperin-Lang (n-2)-fold, exact (SymPy).

Conventions (checked by `selftest`):
  f(x) = c[0] x^n + c[1] x^(n-1) + ... + c[n]   (c[0] != 0)
  Turtle path: P_0 = O = (0,0), d_0 = (1,0); P_{k+1} = P_k + c[k] d_k; d_{k+1} = rot90(d_k)
  (constant left turns, signed lengths).  Lines l_k = P_k + R d_k, k = 0..n;  T = P_{n+1}.
  Bullet path for a parameter x:  X_k = P_k - x b_{k-1} d_k  (k = 1..n), where
  b_0 = c[0], b_k = x b_{k-1} + c[k] (Horner).  X_n = T  <=>  b_n = f(x) = 0.
  Consecutive bullet segments O X_1, X_1 X_2, ..., X_{n-1} X_n are perpendicular for every x.

Alperin-Lang (n-2)-fold (Origami^4, 2009, Sec. 8.2; Hull, Origametry, Thm 4.6):
  fold lines F_j = X_j X_{j+1}, j = 1..n-2 (the bullet segments except the first and last);
  AL6a  : reflection of O in F_1 lies on L1 = line through 2 P_1 - O parallel to l_1
          (equivalently: the foot of O on F_1 lies on l_1; F_1 tangent to the parabola (O, L1));
  AL6b  : reflection of T in F_{n-2} lies on L2 = line through 2 P_n - T parallel to l_{n-1};
  AL1   : F_j perpendicular to F_{j+1}                    (j = 1..n-3);
  AL10  : F_j  cap  F_{j+1} lies on l_{j+1}               (j = 1..n-3, the case L1 = L2 of AL10).
Lines are homogeneous triples (u, v, w): u x + v y + w = 0.
"""
from __future__ import annotations

import sympy as sp


def rot90(d):
    return (-d[1], d[0])


def turtle(c):
    """Return (P, d, ell, T): turtle vertices P_0..P_{n+1}, directions d_0..d_n, lines l_0..l_n."""
    n = len(c) - 1
    P = [(sp.Integer(0), sp.Integer(0))]
    d = [(sp.Integer(1), sp.Integer(0))]
    for k in range(n + 1):
        p, dk = P[-1], d[-1]
        P.append((p[0] + c[k] * dk[0], p[1] + c[k] * dk[1]))
        d.append(rot90(dk))
    d = d[: n + 1]
    ell = [line_through_dir(P[k], d[k]) for k in range(n + 1)]
    return P, d, ell, P[n + 1]


def line_through_dir(p, dvec):
    """Homogeneous line through point p with direction dvec."""
    u, v = -dvec[1], dvec[0]
    return (u, v, -(u * p[0] + v * p[1]))


def line_through(p, q):
    return line_through_dir(p, (q[0] - p[0], q[1] - p[1]))


def meet(L, M):
    """Intersection point of two homogeneous lines (affine, assumes not parallel)."""
    x = L[1] * M[2] - L[2] * M[1]
    y = L[2] * M[0] - L[0] * M[2]
    z = L[0] * M[1] - L[1] * M[0]
    return (x / z, y / z)


def on_line(p, L):
    return L[0] * p[0] + L[1] * p[1] + L[2]


def reflect(p, L):
    u, v, w = L
    s = (u * p[0] + v * p[1] + w) / (u**2 + v**2)
    return (p[0] - 2 * s * u, p[1] - 2 * s * v)


def horner(c, x):
    b = [c[0]]
    for ck in c[1:]:
        b.append(x * b[-1] + ck)
    return b


def bullet(c, x):
    """Bullet points X_1..X_n for parameter x (X_n = T iff f(x) = 0)."""
    P, d, _, _ = turtle(c)
    b = horner(c, x)
    n = len(c) - 1
    return [(P[k][0] - x * b[k - 1] * d[k][0], P[k][1] - x * b[k - 1] * d[k][1]) for k in range(1, n + 1)]


def directrices(c):
    """(L1, L2): directrices of the AL6 parabolas with foci O and T."""
    P, d, ell, T = turtle(c)
    n = len(c) - 1
    O = P[0]
    L1 = line_through_dir((2 * P[1][0] - O[0], 2 * P[1][1] - O[1]), d[1])
    L2 = line_through_dir((2 * P[n][0] - T[0], 2 * P[n][1] - T[1]), d[n - 1])
    return L1, L2


# --- the polynomial system of the (n-2)-fold -------------------------------------------

def al6_eq(F, p, L):
    """(u^2+v^2) * [reflection of p in F lies on L]: homogeneous of degree 2 in F."""
    u, v, w = F
    a = u * p[0] + v * p[1] + w
    return sp.expand((u**2 + v**2) * on_line(p, L) - 2 * a * (L[0] * u + L[1] * v))


def al1_eq(F, G):
    return F[0] * G[0] + F[1] * G[1]


def al10_eq(F, G, L):
    return sp.Matrix([list(F), list(G), list(L)]).det()


def multifold_system(c, F):
    """Equations (with labels) of the Alperin-Lang (n-2)-fold for unknown lines F[0..n-3]."""
    n = len(c) - 1
    k = n - 2
    assert len(F) == k and k >= 1
    P, d, ell, T = turtle(c)
    L1, L2 = directrices(c)
    eqs = [("AL6a(O,L1) on F1", al6_eq(F[0], P[0], L1))]
    for j in range(k - 1):  # turns at X_{j+2}, on line l_{j+2}
        eqs.append((f"AL1  F{j+1} perp F{j+2}", al1_eq(F[j], F[j + 1])))
        eqs.append((f"AL10 F{j+1}^F{j+2} on l{j+2}", al10_eq(F[j], F[j + 1], ell[j + 2])))
    eqs.append((f"AL6b(T,L2) on F{k}", al6_eq(F[k - 1], T, L2)))
    return eqs


def chain_folds(c, t):
    """Fold lines F_1..F_{n-2} of the chain with F_1 = tangent of the parabola (O, L1) whose foot is
    X_1 = P_1 + t d_1, and F_{j+1} = perpendicular to F_j through F_j cap l_{j+1} (AL1 + AL10).
    For t = -x c[0] these are the bullet segments X_j X_{j+1}; unlike `line_through(X_j, X_{j+1})`
    this stays defined when a bullet segment has length 0 (Horner value b_j = 0)."""
    n = len(c) - 1
    P, d, ell, _ = turtle(c)
    O = P[0]
    X1 = (P[1][0] + t * d[1][0], P[1][1] + t * d[1][1])
    nx, ny = X1[0] - O[0], X1[1] - O[1]
    Fs = [(nx, ny, -(nx * X1[0] + ny * X1[1]))]
    for j in range(1, n - 2):
        Xn = meet(Fs[-1], ell[j + 1])
        Fs.append(line_through_dir(Xn, (Fs[-1][0], Fs[-1][1])))
    return Fs


def folds_from_root(c, x):
    return chain_folds(c, -x * c[0])


def selftest():
    x = sp.Symbol("x")
    for c in ([1, -3, 2], [2, 0, -5, 1], [1, 2, -1, 3, -7, 4]):
        f = sum(ck * x ** (len(c) - 1 - i) for i, ck in enumerate(c))
        X = bullet(c, x)
        _, _, ell, T = turtle(c)
        n = len(c) - 1
        pts = [(sp.Integer(0), sp.Integer(0))] + X
        for k in range(1, n):  # right angles and incidences
            a, b, e = pts[k - 1], pts[k], pts[k + 1]
            assert sp.simplify((b[0] - a[0]) * (e[0] - b[0]) + (b[1] - a[1]) * (e[1] - b[1])) == 0
            assert sp.simplify(on_line(pts[k], ell[k])) == 0
        dx, dy = X[-1][0] - T[0], X[-1][1] - T[1]
        # X_n - T = -(b_n) d_n, so |X_n - T| = |f(x)|
        assert sp.simplify(dx**2 + dy**2 - f**2) == 0
    # zero-coefficient run => spiral similarity X_{k+1} - A = x R (X_k - A) (RESULTADOS R3)
    a, b, e = sp.symbols("a b e")
    c = [sp.Integer(2), sp.Integer(0), sp.Integer(0), sp.Integer(0), a, b, e]
    P, _, _, _ = turtle(c)
    X = bullet(c, x)
    A = P[1]
    for k in range(1, 4):  # X_1..X_4 (0-based X[0..3]) lie in the run at A
        v = (X[k - 1][0] - A[0], X[k - 1][1] - A[1])
        w = (X[k][0] - A[0], X[k][1] - A[1])
        Rv = rot90(v)
        assert sp.expand(w[0] - x * Rv[0]) == 0 and sp.expand(w[1] - x * Rv[1]) == 0
    print("lill.selftest: OK")


if __name__ == "__main__":
    selftest()
