"""k = 2: does letting the DATA DIRECTIONS vary (nonlinear parameters) push the linear framework past
degree 5?  Same configurations as search_linear.py, but rdir() returns symbols.  For each configuration
with genuine eliminant degree N >= 6 (E divided by its gcd over the offset-data coefficients, which may
depend on the directions), compute the rank of the Jacobian of the coefficient vector of E/g with
respect to ALL data (offsets, points and directions) at random rational points; rank N + 1 means the
k-fold solves GENERIC degree-N equations (dominance, as in Konig-Nedrenco).
Usage: python search_nonlinear_dirs.py
"""
import random
import sympy as sp
import search_linear as sl

x = sl.x


class B2(sl.Builder):
    def rdir(self):
        return sp.Matrix([self.sym("d"), self.sym("d")])


def main():
    k = 2
    cat = sl.row_catalog(k)
    import itertools
    seen = 0
    found = {}
    for kind in ("perp", "al9"):
        rels = [(0, kind)]
        need = (1 if kind == "perp" else 0) + 2
        combos = []
        for m in range(1, need + 1):
            for combo in itertools.combinations_with_replacement(range(len(cat)), m):
                rows = [cat[i] for i in combo]
                if sum(sl.nrows(r) for r in rows) == need:
                    combos.append(rows)
        for rows in combos:
            if kind == "al9":
                continue  # AL9 needs rational rotation tied to data directions; handled with fixed dirs
            b = B2(k, rels, seed=seen)
            for r in rows:
                b.add(*r)
            seen += 1
            E = b.eliminant()
            if E == 0:
                continue
            lin = [s for s in b.data if not str(s).startswith("d")]
            P = sp.Poly(E, *lin)
            cs = P.coeffs()
            g = cs[0]
            for c in cs[1:]:
                g = sp.gcd(g, c)
            Eg = sp.cancel(E / g)
            N = sp.degree(Eg, x)
            if N < 6:
                continue
            cv = sp.Poly(Eg, x).all_coeffs()
            J = sp.Matrix([[sp.diff(c, s) for s in b.data] for c in cv])
            rr = random.Random(seen)
            sub = {s: sp.Rational(rr.randint(-30, 30) or 1, rr.randint(1, 5)) for s in b.data}
            rk = J.subs(sub).rank()
            found.setdefault((int(N), int(rk)), []).append(rows)
    print(f"tested {seen} perp configurations")
    for (N, rk), lst in sorted(found.items(), reverse=True):
        print(f"genuine degree {N}, Jacobian rank {rk} (need {N+1}): {len(lst)} configs, e.g. {lst[0]}")


if __name__ == "__main__":
    main()
