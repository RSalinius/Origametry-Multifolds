"""Symbolic check of the lemmas behind  "k folds solve degree 2k+1"  (docs/RESULTADOS.md, R4).

Directions of the data lines are SYMBOLIC (generic); offsets and points symbolic.  Folds have
normals n_odd = (x, 1), n_even = (1, -x).  We verify, for both parities of the step:
  (H) head AL6 (reflection of O in F_1 on line H):   nu_H(x) w_1 = q_1(x),  nu_H linear and fixed,
      q_1 ranging over ALL polynomials of degree <= 2 as (O, w_H) vary;
  (S) step AL1 + AL10 (reflection in F_{j+1} of F_j cap L on M):
      D(x) w_{j+1} = Q(x) w_j + (1 + x^2) beta(x),   D, Q of degree 2 fixed (depend on the
      directions of L, M only), beta ranging over ALL polynomials of degree <= 1 as (w_L, w_M) vary;
  (C) generic coprimality used in the induction: gcd(Q, (1+x^2) * lambda_L * mu_M * nu) = 1
      for independent generic directions (checked by a resultant being a nonzero polynomial).
Usage: python al10_proof_check.py
"""
import sympy as sp

x = sp.Symbol("x")
w0, w1, wH, wL, wM, o1, o2 = sp.symbols("w0 w1 wH wL wM o1 o2")
h1, h2, l1, l2, m1, m2, g1, g2 = sp.symbols("h1 h2 l1 l2 m1 m2 g1 g2")
N = [sp.Matrix([x, 1]), sp.Matrix([1, -x])]


def refl_pt(Q, n, w):
    return Q - 2 * (n.dot(Q) + w) / n.dot(n) * n


def meet(n1, a, n2, b):
    """Intersection of n1.X + a = 0 and n2.X + b = 0 by Cramer's rule (no pivoting artefacts)."""
    det = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / det, (n2[0] * a - n1[0] * b) / det])


def lin_parts(expr, unknowns):
    num = sp.expand(sp.numer(sp.together(expr)))
    P = sp.Poly(num, *unknowns)
    return {m: sp.factor(c) for m, c in zip(P.monoms(), P.coeffs())}


def span_dim(polys, deg):
    rows = [[sp.Poly(p, x).coeff_monomial(x ** i) for i in range(deg + 1)] for p in polys]
    return sp.Matrix(rows).rank()


def main():
    # (H) head, both parities of n_1
    for par in (0, 1):
        n = N[par]
        e = sp.Matrix([h1, h2]).dot(refl_pt(sp.Matrix([o1, o2]), n, w0)) + wH
        num = sp.expand(sp.numer(sp.together(e)))
        cw = sp.factor(sp.diff(num, w0))
        free = sp.expand(num - sp.diff(num, w0) * w0)
        gens = [sp.diff(free, s) for s in (o1, o2, wH)]
        print(f"(H) parity {par}: coeff of w1 = {cw};  dim span of free part = {span_dim(gens, 2)} (need 3)")
    # (S) step, both parities
    for par in (0, 1):
        nF, nG = N[par], N[1 - par]
        nL, nM = sp.Matrix([l1, l2]), sp.Matrix([m1, m2])
        e = nM.dot(refl_pt(meet(nF, w0, nL, wL), nG, w1)) + wM
        num = sp.expand(sp.numer(sp.together(e)))
        cG = sp.factor(sp.diff(num, w1)); cF = sp.factor(sp.diff(num, w0))
        free = sp.expand(num - sp.diff(num, w1) * w1 - sp.diff(num, w0) * w0)
        g = sp.gcd(sp.gcd(cG, cF), free)
        D, Q, B = sp.factor(cG / g), sp.factor(-cF / g), sp.factor(free / g)
        Bq = sp.cancel(B / (1 + x**2))
        gens = [sp.diff(Bq, s) for s in (wL, wM)]
        print(f"(S) parity {par}: common factor {sp.factor(g)}\n    D = {D}\n    Q = {Q}\n"
              f"    free = (1+x^2) * ({sp.factor(Bq)}),  dim span = {span_dim(gens, 1)} (need 2)")
        # (C) coprimality of Q with 1+x^2, with the linear forms of L, M and with an unrelated direction
        for other, name in ((1 + x**2, "1+x^2"), (sp.expand(D), "D"), (g1 * x + g2, "generic linear form")):
            res = sp.resultant(sp.Poly(sp.expand(Q), x), sp.Poly(sp.expand(other), x))
            print(f"    Res(Q, {name}) = {sp.factor(res)}")


if __name__ == "__main__":
    main()
