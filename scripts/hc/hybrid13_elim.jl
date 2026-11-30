function elim(t, o1, a, l1, l2, m1, m2, q1, q2, s1, s2, T1, T2, d1, wD)
    nn = (t - o1)^2 + a^2                  # |n_F1|^2 with n_F1 = (t - o1, a), F1 through (t, a)
    nF = (t - o1, a); wF = -((t - o1) * t + a * a)
    # reflection of Q in F1 (scaled by nn)
    sF = nF[1] * q1 + nF[2] * q2 + wF
    Qx = q1 * nn - 2 * sF * nF[1]; Qy = q2 * nn - 2 * sF * nF[2]
    n2 = (Qx - s1 * nn, Qy - s2 * nn); mid = (Qx + s1 * nn, Qy + s2 * nn)
    F2 = (2 * nn * n2[1], 2 * nn * n2[2], -(n2[1] * mid[1] + n2[2] * mid[2]))
    n3 = (-n2[2], n2[1])
    k = d1 * n3[1] + 1 * n3[2]
    nn3 = n3[1]^2 + n3[2]^2
    cnum = nn3 * (d1 * T1 + T2 + wD) - 2 * (n3[1] * T1 + n3[2] * T2) * k
    L = (l1, l2, 1); M = (m1, m2, 1)
    X = (F2[2] * L[3] - F2[3] * L[2], F2[3] * L[1] - F2[1] * L[3], F2[1] * L[2] - F2[2] * L[1])
    ns = (n3[1] * X[1] + n3[2] * X[2]) * 2 * k + cnum * X[3]
    Xp = (X[1] * nn3 * 2 * k - 2 * ns * n3[1], X[2] * nn3 * 2 * k - 2 * ns * n3[2], X[3] * nn3 * 2 * k)
    return M[1] * Xp[1] + M[2] * Xp[2] + M[3] * Xp[3]
end
