"""Nonlinear chains generalising Konig-Nedrenco: F_1 (AL6, tangent to a parabola, parameter t),
F_{j+1} determined by AL8 with F_j (rho_{F_j}(Q_j) = rho_{F_{j+1}}(S_j): F_{j+1} = perpendicular
bisector of S_j and rho_{F_j}(Q_j)), last fold AL6.  2k conditions.  Reports the degree in t of the
eliminant after removing spurious factors (factors that do not depend on the data offsets), for
random rational data, and a parameter count.  Usage: python al8_chain.py [kmax]
"""
import random
import sys
import sympy as sp

t = sp.Symbol("t")


def rr(rng):
    return sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 3))


def refl(Pt, L):
    u, v, w = L
    s = (u * Pt[0] + v * Pt[1] + w) / (u**2 + v**2)
    return (Pt[0] - 2 * s * u, Pt[1] - 2 * s * v)


def run(k, seed):
    rng = random.Random(seed)
    # head: parabola focus O, directrix y = -1 shifted: tangents parametrised by foot point
    O = (rr(rng), rr(rng)); a = rr(rng)
    X1 = (t, a)                        # foot of O on F_1 lies on the line y = a (vertex tangent)
    nx, ny = X1[0] - O[0], X1[1] - O[1]
    F = (nx, ny, -(nx * X1[0] + ny * X1[1]))
    for j in range(k - 1):
        Q = (rr(rng), rr(rng)); S = (rr(rng), rr(rng))
        Qp = refl(Q, F)
        n = (sp.cancel(Qp[0] - S[0]), sp.cancel(Qp[1] - S[1]))
        mid = ((Qp[0] + S[0]) / 2, (Qp[1] + S[1]) / 2)
        F = (n[0], n[1], sp.cancel(-(n[0] * mid[0] + n[1] * mid[1])))
    T = (rr(rng), rr(rng)); L = (rr(rng), rr(rng), rr(rng))
    Tp = refl(T, F)
    cond = sp.together(L[0] * Tp[0] + L[1] * Tp[1] + L[2])
    num = sp.factor_list(sp.numer(cond))
    return num


def main():
    kmax = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for k in range(2, kmax + 1):
        fl = run(k, seed=k)
        degs = sorted([(int(sp.degree(f, t)), int(m)) for f, m in fl[1]], reverse=True)
        print(f"k={k}: factor degrees (deg, mult) of the AL6 condition: {degs}")


if __name__ == "__main__":
    main()



def eliminant_num(k, z, eps=None, idx=None):
    """AL6 condition numerator (polynomial in t [and eps]) for data vector z (rationals);
    if idx is given, z[idx] is replaced by z[idx] + eps."""
    z = list(z)
    if idx is not None:
        z[idx] = z[idx] + eps
    it = iter(z)
    O = (next(it), next(it)); a = next(it)
    X1 = (t, a)
    nx, ny = X1[0] - O[0], X1[1] - O[1]
    F = (nx, ny, -(nx * X1[0] + ny * X1[1]))
    for j in range(k - 1):
        Q = (next(it), next(it)); S = (next(it), next(it))
        Qp = refl(Q, F)
        n = (sp.cancel(Qp[0] - S[0]), sp.cancel(Qp[1] - S[1]))
        mid = ((Qp[0] + S[0]) / 2, (Qp[1] + S[1]) / 2)
        F = (n[0], n[1], sp.cancel(-(n[0] * mid[0] + n[1] * mid[1])))
    T = (next(it), next(it)); L = (next(it), next(it), sp.Integer(1))
    Tp = refl(T, F)
    return sp.expand(sp.numer(sp.together(L[0] * Tp[0] + L[1] * Tp[1] + L[2])))


def dominance(k, seed=0):
    """Rank of {d num/d z_i} together with num itself (scaling), as coefficient vectors in t.
    The genuine eliminant is the whole numerator here (checked: irreducible, no spurious factor).
    Rank N + 1 = dominance onto degree-N polynomials (generic solvability)."""
    rng = random.Random(seed)
    nd = 3 + 4 * (k - 1) + 4
    z = [sp.Rational(rng.randint(-20, 20) or 1, rng.randint(1, 4)) for _ in range(nd)]
    eps = sp.Symbol("eps")
    base = eliminant_num(k, z)
    N = int(sp.degree(base, t))
    fl = sp.factor_list(base)
    assert len(fl[1]) == 1 and int(sp.degree(fl[1][0][0], t)) == N, fl
    vec = lambda p: [sp.Poly(p, t).coeff_monomial(t**i) for i in range(N + 1)]
    rows = [vec(base)]
    for i in range(nd):
        num = eliminant_num(k, z, eps, i)
        d = sp.expand(sp.diff(num, eps).subs(eps, 0))
        # num may carry an eps-dependent constant factor; derivative still lies in tangent+scaling
        rows.append(vec(d))
    return N, sp.Matrix(rows).rank(), nd


if __name__ == "__main__" and len(sys.argv) > 2 and sys.argv[2] == "dom":
    for k in range(2, int(sys.argv[1]) + 1):
        N, rk, nd = dominance(k, seed=k)
        print(f"k={k}: eliminant degree N={N}, data={nd}, rank (tangent + scaling)={rk}, need {N+1} for dominance")
