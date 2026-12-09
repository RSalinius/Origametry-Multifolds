"""Find simple integer directions for which all non-degeneracy hypotheses of the Lean theorem
`R4_surj` hold for EVERY k, and print Bezout certificates (a, b with a Q + b l = 1) for Lean.

Q_j and D_j depend only on the parity of j (nrm has period 4 up to sign); t_k on the parity of k.
Usage: python lean_certificates.py
"""
import itertools
import sympy as sp

X = sp.Symbol("X")
n = {0: (X, 1), 1: (-1, X)}           # nrm 0, nrm 1 ; nrm 2 = -nrm 0, nrm 3 = -nrm 1


def dot(a, v):
    return sp.expand(a[0] * v[0] + a[1] * v[1])


def check(hd, L, M, tau):
    if L[0] * M[1] - L[1] * M[0] == 0 or hd == (0, 0) or tau[0] * tau[1] == 0:
        return None
    nu = X**2 + 1
    Qe = sp.expand(-(dot(M, n[0]) * dot(L, n[1]) + dot(M, n[1]) * dot(L, n[0])))
    Qo = sp.expand(-(dot(M, n[1]) * dot(L, (-X, -1)) + dot(M, (-X, -1)) * dot(L, n[1])))
    lins = {"head": dot(hd, n[0]), "Le": dot(L, n[1]), "Me": dot(M, n[1]),
            "Lo": dot(L, n[0]), "Mo": dot(M, n[0])}   # D_even uses nrm 1, D_odd uses nrm 2 = -nrm 0
    for Q in (Qe, Qo):
        if sp.degree(Q, X) != 2:
            return None
        for l in list(lins.values()) + [nu]:
            if sp.degree(l, X) < 1 or sp.degree(sp.gcd(Q, l), X) > 0:
                return None
    # tail roots: even k: tau.(X,1); odd k: tau.(-1,X)
    roots_t = [sp.solve(dot(tau, n[0]), X)[0], sp.solve(dot(tau, n[1]), X)[0]]
    for r in roots_t:
        for l in lins.values():
            if l.subs(X, r) == 0:
                return None
    return Qe, Qo, lins, roots_t


import random
best = None
rnd = random.Random(0)
vals = [-3, -2, -1, 1, 2, 3]
for _ in range(400):
    hd, L, M, tau = [(rnd.choice(vals), rnd.choice(vals)) for _ in range(4)]
    res = check(hd, L, M, tau)
    if res:
        score = sum(abs(v) for v in hd + L + M + tau)
        if best is None or score < best[0]:
            best = (score, hd, L, M, tau, res)
score, hd, L, M, tau, (Qe, Qo, lins, roots_t) = best
print("directions: hd", hd, "L", L, "M", M, "tau", tau)
print("Q_even =", Qe, "  Q_odd =", Qo)
print("linear factors:", lins, " tail roots:", roots_t)
for name, Q in (("Qe", Qe), ("Qo", Qo)):
    for lname, l in list(lins.items()) + [("nu", X**2 + 1)]:
        a, b, g = sp.gcdex(sp.Poly(Q, X), sp.Poly(l, X))
        a, b = sp.expand(a.as_expr() / g.as_expr()), sp.expand(b.as_expr() / g.as_expr())
        assert sp.expand(a * Q + b * l - 1) == 0
        print(f"CERT {name} {lname}: a = {a} ; b = {b}")
