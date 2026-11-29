"""Structure of the eliminant of the 3-fold hybrid (AL6, AL8, AL1+AL10, AL6) -- inversion study.

Geometry (head normalised by a similarity: focus O = (0,0), vertex tangent y = 1):
  F1 : t X + Y - (t^2 + 1) = 0           (tangent of the parabola x^2 = 4(y - ...); foot (t, 1))
  F2 : perpendicular bisector of S and Q' = rho_F1(Q)                      (AL8)
  F3 : perpendicular to F2 (AL1), i.e. parallel to Q' - S, and
       tangent to the parabola with focus T and directrix D (tail AL6), i.e. c = c(T, w_D)
  AL10: rho_F3(F2 cap L) lies on M.
All lines homogeneous.  We check: E is linear in L = (l1,l2,l3), linear in M = (m1,m2,m3)
and affine in (T1, T2, wD) -- a multilinear structure -- and report degrees in t and in (q, s).
Usage: python hybrid13_structure.py
"""
import sympy as sp

t = sp.Symbol("t")
q1, q2, s1, s2 = sp.symbols("q1 q2 s1 s2")
l1, l2, l3, m1, m2, m3 = sp.symbols("l1 l2 l3 m1 m2 m3")
T1, T2, d1, d2, wD = sp.symbols("T1 T2 d1 d2 wD")


def eliminant(v):
    """E(t) (numerator, homogeneous construction) for a dict v of data values (numbers or symbols)."""
    q1, q2, s1, s2 = v["q1"], v["q2"], v["s1"], v["s2"]
    nn = t**2 + 1
    a = t * q1 + q2 - nn
    Qx, Qy = q1 * nn - 2 * a * t, q2 * nn - 2 * a
    n2 = sp.Matrix([Qx - s1 * nn, Qy - s2 * nn])
    mid = sp.Matrix([Qx + s1 * nn, Qy + s2 * nn])
    F2 = sp.Matrix([2 * nn * n2[0], 2 * nn * n2[1], -(n2.dot(mid))])
    n3 = sp.Matrix([-n2[1], n2[0]])
    nD = sp.Matrix([v["d1"], v["d2"]]); T = sp.Matrix([v["T1"], v["T2"]])
    # c from tail AL6:  (n3.n3)(nD.T + wD) - 2(n3.T + c)(nD.n3) = 0
    k = nD.dot(n3)
    c_num = n3.dot(n3) * (nD.dot(T) + v["wD"]) - 2 * n3.dot(T) * k     # c = c_num / (2k)
    L = sp.Matrix([v["l1"], v["l2"], v["l3"]]); M = sp.Matrix([v["m1"], v["m2"], v["m3"]])
    X = F2.cross(L)
    # scale everything by 2k to keep polynomial: s_num*2k = (n3.x)*2k + c_num*X3
    num_s = (n3[0] * X[0] + n3[1] * X[1]) * 2 * k + c_num * X[2]
    nn3 = n3.dot(n3)
    Xp = sp.Matrix([X[0] * nn3 * 2 * k - 2 * num_s * n3[0],
                    X[1] * nn3 * 2 * k - 2 * num_s * n3[1],
                    X[2] * nn3 * 2 * k])
    return sp.expand(M.dot(Xp))


NAMES = ["q1", "q2", "s1", "s2", "l1", "l2", "l3", "m1", "m2", "m3", "T1", "T2", "d1", "d2", "wD"]


def main():
    import random
    rng = random.Random(1)
    base = {n: sp.Rational(rng.randint(-9, 9) or 1, rng.randint(1, 3)) for n in NAMES}
    E = eliminant(base)
    fl = sp.factor_list(E)
    print("deg_t E =", sp.degree(E, t), " factors:", [(int(sp.degree(f, t)), int(m)) for f, m in fl[1]])
    for name, grp in (("L", ("l1", "l2", "l3")), ("M", ("m1", "m2", "m3")), ("T,wD", ("T1", "T2", "wD")),
                      ("q", ("q1", "q2")), ("s", ("s1", "s2")), ("nD", ("d1", "d2"))):
        v = dict(base); syms = [sp.Symbol(g) for g in grp]
        v.update({g: sy for g, sy in zip(grp, syms)})
        Eg = eliminant(v)
        print(f"degree of E in {name}: {sp.Poly(Eg, *syms).total_degree()}")
    return E


if __name__ == "__main__":
    main()
