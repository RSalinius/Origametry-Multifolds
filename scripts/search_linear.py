"""Exhaustive search in the (extended) linear framework for k-folds solving degree > 2k+1.

Folds F_0..F_{k-1}; F_0 has normal (x, 1).  Each F_j (j >= 1) gets its direction from a parent p < j:
  "perp": AL1 (F_j perp F_p), 1 equation, and then F_j needs one more (offset) row from the catalog;
  "al9" : AL9 rho_p(L1) = rho_j(L2), 2 equations: a fixed rotation of the direction (rational, chosen
          via the data directions) plus its own offset row.
Rows (linear in fold offsets and data offsets/points once directions are fixed):
  single fold: AL3 (through P), AL6 (rho(P) on L)
  pairs (a, b), both orders: AL5, AL7, AL8 (2 rows), AL10 general, AL10 with L1 = L2.
Total offset rows = k + 1 (= #perp folds + #al9 offset rows + 2 free rows; AL8 counts 2).
E = consistency determinant (linear in the data).  We report the genuine degree N (after removing the
data-independent factor) and whether data -> coefficients is onto P_N (rank N + 1).
Usage: python search_linear.py k [max_configs]
"""
import itertools
import random
import sys

import sympy as sp

x = sp.Symbol("x")


def refl_pt(Q, n, w):
    return Q - 2 * (n.dot(Q) + w) / n.dot(n) * n


def meet(n1, a, n2, b):
    det = n1[0] * n2[1] - n1[1] * n2[0]
    return sp.Matrix([(n1[1] * b - n2[1] * a) / det, (n2[0] * a - n1[0] * b) / det])


def refl_line(nl, wl, n, w):
    nn = n.dot(n)
    return nl * nn - 2 * nl.dot(n) * n, wl * nn - 2 * nl.dot(n) * w


ROT = [(sp.Rational(3, 5), sp.Rational(4, 5)), (sp.Rational(5, 13), sp.Rational(12, 13)),
       (sp.Rational(8, 17), sp.Rational(15, 17))]


class Builder:
    def __init__(self, k, rels, seed):
        self.rng = random.Random(seed)
        self.k = k
        self.W = sp.symbols(f"w0:{k}")
        self.data = []
        self.n = [sp.Matrix([x, 1])]
        self.rows = []
        for j, (p, kind) in enumerate(rels, start=1):
            if kind == "perp":
                self.n.append(sp.Matrix([-self.n[p][1], self.n[p][0]]))
            else:  # al9: rotation by phi; L1 direction d1 arbitrary, L2 direction = d1 rotated by 2 phi
                c, s = ROT[(j - 1) % len(ROT)]
                nj = sp.Matrix([c * self.n[p][0] - s * self.n[p][1], s * self.n[p][0] + c * self.n[p][1]])
                self.n.append(nj)
                n1 = self.rdir()
                c2, s2 = c * c - s * s, 2 * c * s
                # reflections: image direction 2*theta_F - theta_L; equal iff theta_L2 - theta_L1 = 2 phi
                n2 = sp.Matrix([c2 * n1[0] - s2 * n1[1], s2 * n1[0] + c2 * n1[1]])
                w1, w2 = self.sym("a"), self.sym("a")
                A_n, A_w = refl_line(n1, w1, self.n[p], self.W[p])
                B_n, B_w = refl_line(n2, w2, nj, self.W[j])
                par = sp.simplify(A_n[0] * B_n[1] - A_n[1] * B_n[0])
                assert par == 0, "AL9 directions not parallel"
                i = 0 if A_n[0] != 0 else 1
                self.rows.append(A_w * B_n[i] - B_w * A_n[i])

    def rdir(self):
        return sp.Matrix([sp.Rational(self.rng.randint(-9, 9) or 1, self.rng.randint(1, 4)),
                          sp.Rational(self.rng.randint(-9, 9) or 1, self.rng.randint(1, 4))])

    def sym(self, base):
        s = sp.Symbol(f"{base}{len(self.data)}")
        self.data.append(s)
        return s

    def point(self):
        return sp.Matrix([self.sym("p"), self.sym("p")])

    def add(self, kind, a, b=None):
        n, W = self.n, self.W
        if kind == "AL3":
            self.rows.append(n[a].dot(self.point()) + W[a])
        elif kind == "AL6":
            self.rows.append(self.rdir().dot(refl_pt(self.point(), n[a], W[a])) + self.sym("l"))
        elif kind == "AL5":
            self.rows.append(n[b].dot(refl_pt(self.point(), n[a], W[a])) + W[b])
        elif kind == "AL7":
            self.rows.append(self.rdir().dot(refl_pt(refl_pt(self.point(), n[a], W[a]), n[b], W[b])) + self.sym("l"))
        elif kind == "AL8":
            P, Q = self.point(), self.point()
            d = refl_pt(P, n[a], W[a]) - refl_pt(Q, n[b], W[b])
            self.rows.extend([d[0], d[1]])
        elif kind == "AL10":
            Lp = meet(n[a], W[a], self.rdir(), self.sym("l"))
            self.rows.append(self.rdir().dot(refl_pt(Lp, n[b], W[b])) + self.sym("l"))
        elif kind == "AL10eq":
            self.rows.append(self.rdir().dot(meet(n[a], W[a], n[b], W[b])) + self.sym("l"))

    def eliminant(self):
        lin = [sp.expand(sp.numer(sp.together(e))) for e in self.rows]
        M = sp.Matrix([[sp.diff(e, w) for w in self.W] + [sp.expand(e.subs({w: 0 for w in self.W}))] for e in lin])
        return sp.expand(M.det(method="berkowitz"))


def score(E, data):
    if E == 0:
        return None
    P = sp.Poly(E, *data)
    cs = P.coeffs()
    g = cs[0]
    for c in cs[1:]:
        g = sp.gcd(g, c)
    Eg = sp.cancel(E / g)
    N = sp.degree(Eg, x)
    rows = []
    for s in data:
        d = sp.Poly(sp.diff(Eg, s), x)
        rows.append([d.coeff_monomial(x ** i) for i in range(N + 1)])
    rk = sp.Matrix(rows).rank()
    return int(N), int(rk), str(sp.factor(g))


def row_catalog(k):
    cat = []
    for a in range(k):
        cat += [("AL3", a, None), ("AL6", a, None)]
    for a, b in itertools.permutations(range(k), 2):
        cat += [("AL5", a, b), ("AL7", a, b), ("AL10", a, b)]
        if a < b:
            cat += [("AL8", a, b), ("AL10eq", a, b)]
    return cat


def nrows(r):
    return 2 if r[0] == "AL8" else 1


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 2
    maxc = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    cat = row_catalog(k)
    best = {}
    count = 0
    rel_choices = [list(zip(ps, kinds)) for ps in itertools.product(*[range(j) for j in range(1, k)])
                   for kinds in itertools.product(("perp", "al9"), repeat=k - 1)]
    rng = random.Random(0)
    configs = []
    for rels in rel_choices:
        need = sum(1 for _, kd in rels if kd == "perp") + 2
        for combo in itertools.combinations_with_replacement(range(len(cat)), need):
            rows = [cat[i] for i in combo]
            tot = sum(nrows(r) for r in rows)
            if tot != need:
                # AL8 uses two slots: allow combos whose total equals need
                continue
            configs.append((rels, rows))
        # combos containing AL8 with fewer entries
        for m in range(1, need):
            for combo in itertools.combinations_with_replacement(range(len(cat)), m):
                rows = [cat[i] for i in combo]
                if sum(nrows(r) for r in rows) == need and any(r[0] == "AL8" for r in rows):
                    configs.append((rels, rows))
    rng.shuffle(configs)
    print(f"k={k}: {len(configs)} configurations (testing up to {maxc})")
    top = []
    for rels, rows in configs[:maxc]:
        b = Builder(k, rels, seed=count)
        for r in rows:
            b.add(*r)
        count += 1
        try:
            res = score(b.eliminant(), b.data)
        except Exception as e:  # degenerate configuration
            continue
        if res is None:
            continue
        N, rk, g = res
        solv = N if rk == N + 1 else None
        if solv is not None:
            best.setdefault(N, []).append((rels, rows, g))
    for N in sorted(best, reverse=True)[:4]:
        print(f"surjective onto degree {N}: {len(best[N])} configurations; e.g.")
        for rels, rows, g in best[N][:3]:
            print("   rels", rels, "rows", rows, "fixed factor", g)


if __name__ == "__main__":
    main()
