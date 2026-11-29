"""Hybrid chains: head AL6 (F_1 tangent to a parabola, parameter t), then steps
  "8" : F_{j+1} = perpendicular bisector of S and rho_{F_j}(Q)          (AL8, 2 conditions)
  "10": F_{j+1} perp F_j (AL1) and rho_{F_{j+1}}(F_j cap L) on M          (AL10 general)
and tail AL6.  For random rational data: degree N of the genuine eliminant (largest irreducible
factor; other factors reported) and rank of {d E / d z_i} + {E} (need N + 1 for dominance =
generic solvability of degree-N equations).  Usage: python hybrid_chain.py
"""
import random
import sys
import sympy as sp

t, eps = sp.Symbol("t"), sp.Symbol("eps")


def refl(Pt, L):
    u, v, w = L
    s = (u * Pt[0] + v * Pt[1] + w) / (u**2 + v**2)
    return (Pt[0] - 2 * s * u, Pt[1] - 2 * s * v)


def meet(L, M):
    d = L[0] * M[1] - L[1] * M[0]
    return ((L[1] * M[2] - L[2] * M[1]) / d, (L[2] * M[0] - L[0] * M[2]) / d)


def ndata(seq):
    return 3 + 4 * len(seq) + 4


def eliminant(seq, z, idx=None):
    z = list(z)
    if idx is not None:
        z[idx] = z[idx] + eps
    it = iter(z)
    O = (next(it), next(it)); a = next(it)
    nx, ny = t - O[0], a - O[1]
    F = (nx, ny, -(nx * t + ny * a))
    for st in seq:
        if st == "8":
            Q = (next(it), next(it)); S = (next(it), next(it))
            Qp = refl(Q, F)
            n = (sp.cancel(Qp[0] - S[0]), sp.cancel(Qp[1] - S[1]))
            F = (n[0], n[1], sp.cancel(-(n[0] * (Qp[0] + S[0]) + n[1] * (Qp[1] + S[1])) / 2))
        else:
            L = (next(it), next(it), sp.Integer(1)); M = (next(it), next(it), sp.Integer(1))
            c = sp.Symbol("c")
            G = (-F[1], F[0], c)
            Pp = refl(meet(F, L), G)
            cond = sp.numer(sp.together(M[0] * Pp[0] + M[1] * Pp[1] + M[2]))
            cs = sp.solve(cond, c)
            assert len(cs) == 1
            F = (G[0], G[1], sp.cancel(cs[0]))
    T = (next(it), next(it)); L = (next(it), next(it), sp.Integer(1))
    Tp = refl(T, F)
    return sp.expand(sp.numer(sp.together(L[0] * Tp[0] + L[1] * Tp[1] + L[2])))


def analyse(seq, seed=0):
    rng = random.Random(seed)
    nd = ndata(seq)
    z = [sp.Rational(rng.randint(-20, 20) or 1, rng.randint(1, 4)) for _ in range(nd)]
    base = eliminant(seq, z)
    fl = sp.factor_list(base)
    facs = sorted([(int(sp.degree(f, t)), int(m)) for f, m in fl[1]], reverse=True)
    N = int(sp.degree(base, t))
    vec = lambda p: [sp.Poly(p, t).coeff_monomial(t**i) for i in range(N + 1)]
    rows = [vec(base)]
    for i in range(nd):
        d = sp.expand(sp.diff(eliminant(seq, z, i), eps).subs(eps, 0))
        rows.append(vec(d))
    return N, facs, sp.Matrix(rows).rank(), nd


if __name__ == "__main__":
    seqs = sys.argv[1:] or ["10", "8", "10,10", "8,10", "10,8", "8,8", "8,10,10", "10,8,10", "10,10,8"]
    for s in seqs:
        seq = [x for x in s.split(",") if x]
        N, facs, rk, nd = analyse(seq, seed=len(s))
        k = len(seq) + 1
        print(f"k={k} steps {seq}: N={N} factors {facs}, data {nd}, rank {rk} / {N+1} -> "
              f"{'DOMINANT' if rk == N + 1 else 'not dominant'}   [R4: {2*k+1}]", flush=True)


def genuine_rank(seq, seed=0):
    """Tangent rank of the GENUINE factor g (largest-degree irreducible factor) of E = s*g:
    from E' = s' g + s g' (unique modulo (s', g') ~ (s' + l s, g' - l g)), collect g' and g itself;
    rank = dim of the tangent cone of the g-family + 1 (scaling).  Need deg g + 1 for dominance."""
    rng = random.Random(seed)
    nd = ndata(seq)
    z = [sp.Rational(rng.randint(-20, 20) or 1, rng.randint(1, 4)) for _ in range(nd)]
    E = eliminant(seq, z)
    fl = sp.factor_list(E)
    g = max(fl[1], key=lambda fm: sp.degree(fm[0], t))[0]
    s = sp.cancel(E / g)
    dg, ds = int(sp.degree(g, t)), int(sp.degree(s, t))
    vec = lambda p, n: [sp.Poly(p, t).coeff_monomial(t**i) for i in range(n + 1)]
    rows = [vec(g, dg)]
    for i in range(nd):
        Ep = sp.expand(sp.diff(eliminant(seq, z, i), eps).subs(eps, 0))
        a = sp.symbols(f"a0:{ds+1}"); b = sp.symbols(f"b0:{dg+1}")
        A = sum(c * t**j for j, c in enumerate(a)); B = sum(c * t**j for j, c in enumerate(b))
        eqs = sp.Poly(sp.expand(A * g + B * s - Ep), t).all_coeffs()
        sol = sp.solve(eqs, list(a) + list(b), dict=True)
        assert sol, "E' not in s'g + s g' (degree bookkeeping)"
        free = {c: 0 for c in list(a) + list(b) if c not in sol[0]}
        rows.append([sp.sympify(sol[0].get(c, c)).subs(free) for c in b])
    return dg, ds, sp.Matrix(rows).rank(), nd
