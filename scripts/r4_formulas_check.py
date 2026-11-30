"""Check the closed formulas used in the R4 note (paper/r4_note.tex), symbolically.

Fold F: n.X + w = 0, next fold F': n'.X + w' = 0 with n' = J n (rotation by 90 deg), nu = |n|^2.
(S) AL10: reflection in F' of F cap L lies on M  <=>
    2 (nL.n')(nM.n') w' = -[(nM.n)(nL.n') + (nM.n')(nL.n)] w + nu [(nM.n') wL + (nL.n') wM]
(H) AL6: reflection of O in F lies on H  <=>  2 (nH.n) w = nu (nH.O + wH) - 2 (n.O)(nH.n)
Also: at x = i, n' = i n (so Res(Q, 1 + x^2) != 0), and Q at a root of nL.n' equals
-(nM.n')(nL.n).  Usage: python r4_formulas_check.py
"""
import sympy as sp

x, w, wp, wL, wM, wH, o1, o2 = sp.symbols("x w wp wL wM wH o1 o2")
l1, l2, m1, m2, h1, h2 = sp.symbols("l1 l2 m1 m2 h1 h2")


def refl(P, n, c):
    return P - 2 * (n.dot(P) + c) / n.dot(n) * n


def main():
    for par, n in ((0, sp.Matrix([x, 1])), (1, sp.Matrix([1, -x]))):
        npr = sp.Matrix([-n[1], n[0]])
        nu = n.dot(n)
        nL, nM, nH, O = sp.Matrix([l1, l2]), sp.Matrix([m1, m2]), sp.Matrix([h1, h2]), sp.Matrix([o1, o2])
        det = n[0] * nL[1] - n[1] * nL[0]
        P = sp.Matrix([(n[1] * wL - nL[1] * w) / det, (nL[0] * w - n[0] * wL) / det])  # F cap L
        al10 = nM.dot(refl(P, npr, wp)) + wM
        D = 2 * nL.dot(npr) * nM.dot(npr)
        Q = -(nM.dot(n) * nL.dot(npr) + nM.dot(npr) * nL.dot(n))
        B = nu * (nM.dot(npr) * wL + nL.dot(npr) * wM)
        rel = D * wp - Q * w - B
        ratio = sp.simplify(sp.together(al10) / rel)
        print(f"parity {par}: AL10 condition / (D w' - Q w - beta) = {ratio}  (must be free of w, w', wL, wM)")
        al6 = nH.dot(refl(O, n, w)) + wH
        rel6 = 2 * nH.dot(n) * w - (nu * (nH.dot(O) + wH) - 2 * n.dot(O) * nH.dot(n))
        print(f"parity {par}: AL6 condition / relation = {sp.simplify(sp.together(al6) / rel6)}")
        print(f"   n' - i n at x = i: {sp.simplify((npr - sp.I * n).subs(x, sp.I)).T};  "
              f"Res(Q, 1+x^2) = {sp.factor(sp.resultant(sp.expand(Q), 1 + x**2, x))}")


if __name__ == "__main__":
    main()
