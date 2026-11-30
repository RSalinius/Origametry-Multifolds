"""Explicit 2-fold solution of x^5 = 2 by the R4 construction (2FA AL1 6ab 10a), exact check.

Folds F1: x X + Y + w1 = 0 (normal n = (x, 1)) and F2: -X + x Y + w2 = 0 (normal n' = J n), so
F1 perp F2 (AL1).  Data (found by r4 search; directions simple, offsets from the linear system):
  head  AL6 : reflection of O_h = (1/4, 1) in F1 lies on H: y = 1/2
  AL10      : reflection in F2 of F1 cap L, L: x = 0, lies on M: x - 2y = 1/2
  tail  AL6 : reflection of O_t = (0, 1) in F2 lies on T: y = 0
The eliminant is E = 8 (x^5 - 2); at x0 = 2^(1/5) all three alignments vanish exactly.
Usage: python r4_example_quintic.py
"""
import sympy as sp

x = sp.Symbol("x")
w1, w2 = sp.symbols("w1 w2")


def refl(P, n, c):
    return P - 2 * (n.dot(P) + c) / n.dot(n) * n


def meet(n1, a, n2, b):
    d = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / d, (n2[0] * a - n1[0] * b) / d])


def main():
    n, npr = sp.Matrix([x, 1]), sp.Matrix([-1, x])
    Oh, nH, wH = sp.Matrix([sp.Rational(1, 4), 1]), sp.Matrix([0, 1]), -sp.Rational(1, 2)
    nL, wL = sp.Matrix([1, 0]), 0
    nM, wM = sp.Matrix([1, -2]), -sp.Rational(1, 2)
    Ot, nT, wT = sp.Matrix([0, 1]), sp.Matrix([0, 1]), 0
    conds = [nH.dot(refl(Oh, n, w1)) + wH,
             nM.dot(refl(meet(n, w1, nL, wL), npr, w2)) + wM,
             nT.dot(refl(Ot, npr, w2)) + wT]
    lin = [sp.expand(sp.numer(sp.together(e))) for e in conds]
    Mx = sp.Matrix([[sp.diff(e, w1), sp.diff(e, w2), e.subs({w1: 0, w2: 0})] for e in lin])
    print("E =", sp.factor(Mx.det()))
    s = sp.solve([lin[0], lin[2]], [w1, w2], dict=True)[0]
    print("w1(x) =", sp.factor(s[w1]), "  w2(x) =", sp.factor(s[w2]))
    x0 = 2 ** sp.Rational(1, 5)
    sub = {x: x0, w1: s[w1].subs(x, x0), w2: s[w2].subs(x, x0)}
    print("alignments at 2^(1/5):", [sp.simplify(e.subs(sub)) for e in conds])


if __name__ == "__main__":
    main()
