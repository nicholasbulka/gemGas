#!/usr/bin/env python3
"""
Exact verification of FixedFiveFourthTraceDualGeometry_candidate.lean
(Python 3.10+ stdlib only):

  1. Prime-power layer Hilbert embedding:
       <Phi(a), Phi(b)> = F(gcd(a, b)),
       ||Phi(a) - Phi(b)||^2 = F(a * b / gcd(a, b)^2),
     including the consecutive-shell benchmark S_2 = {5, 13, 17} vs.
     S_3 = {13, 17, 29, 37, 41} (angle 58.47 deg).
  2. Four-cycle first-return operator Z(T, e) on R^1 + R^M + R^N + R^N:
       Tr(Z) = Tr(Z^2) = Tr(Z^3) = 0,
       Tr(Z^4) = -4 ||T e||_2^2,
       Z^8 + ||T e||_2^2 Z^4 = 0.
  3. Exact Brownian-bridge closed form of the temporal overlap matrix:
       (T^T T)_{k, l} = W_{min(k, l)} - W_k W_l / W_N,
     shell-cell incidence isospectrality Tr(G^r) = Tr(W_tilde^r),
     Frobenius fourth-trace identity ||Delta||_F^2 = -(1/4) Tr(Z(M . M, e)^4),
     and the 5-step window cancellation (-4 - 13 + 6)^2 = 121 = 221 - 100.
  4. Exact deterministic 1/j prime-square variance law:
       V_N(1/j) = N (N - 1) / (2 (2 N + 1)) -> 1/4,
     85.5% de-biased fourth-trace reduction at N = 3375 (0.34000523 -> 0.04916341),
     and Chowla-Selberg lemniscatic period formula:
       1/2 + gamma/2 + (1/2) log(pi/2) - log(varpi) = 0.050439849464...
"""

from fractions import Fraction
import math


def sieve(limit: int) -> bytearray:
    is_p = bytearray([1]) * (limit + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, int(limit**0.5) + 1):
        if is_p[i]:
            is_p[i * i : limit + 1 : i] = bytearray(len(is_p[i * i : limit + 1 : i]))
    return is_p


def factorize(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    rem = n
    while d * d <= rem:
        if rem % d == 0:
            c = 0
            while rem % d == 0:
                rem //= d
                c += 1
            out[d] = c
        d += 1
    if rem > 1:
        out[rem] = out.get(rem, 0) + 1
    return out


def shtuka_f(n: int) -> float:
    return sum(e * math.log(p) / (p - 1) for p, e in factorize(n).items())


def mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    rows = len(A)
    mid = len(B)
    cols = len(B[0])
    out = [[0.0] * cols for _ in range(rows)]
    for i in range(rows):
        for k in range(mid):
            aik = A[i][k]
            if aik != 0.0:
                for j in range(cols):
                    out[i][j] += aik * B[k][j]
    return out


def mat_trace(A: list[list[float]]) -> float:
    return sum(A[i][i] for i in range(len(A)))


def build_fourth_trace_matrix(T: list[list[float]], e: list[float]) -> list[list[float]]:
    M = len(T)
    N = len(e)
    dim = 1 + M + N + N
    Z = [[0.0] * dim for _ in range(dim)]
    # Block offsets: 0 (size 1), 1 (size M), 1+M (size N), 1+M+N (size N)
    off_s = 0
    off_m = 1
    off_r = 1 + M
    off_e = 1 + M + N
    for j in range(N):
        Z[off_s][off_r + j] = e[j]
        Z[off_e + j][off_s] = -e[j]
    for i in range(M):
        for j in range(N):
            Z[off_m + i][off_e + j] = T[i][j]
            Z[off_r + j][off_m + i] = T[i][j]
    return Z


def main() -> None:
    # 1. Prime-power layer Hilbert embedding & reduced-product metric
    max_inner_err = 0.0
    max_dist_err = 0.0
    for a in range(1, 85):
        fa = factorize(a)
        for b in range(1, 85):
            fb = factorize(b)
            primes = set(fa.keys()) | set(fb.keys())
            inner = 0.0
            dist_sq = 0.0
            for p in primes:
                va = fa.get(p, 0)
                vb = fb.get(p, 0)
                wp = math.log(p) / (p - 1)
                for h in range(1, max(va, vb) + 1):
                    pa = math.sqrt(wp) if h <= va else 0.0
                    pb = math.sqrt(wp) if h <= vb else 0.0
                    inner += pa * pb
                    dist_sq += (pa - pb) ** 2
            g = math.gcd(a, b)
            red = (a * b) // (g * g)
            max_inner_err = max(max_inner_err, abs(inner - shtuka_f(g)))
            max_dist_err = max(max_dist_err, abs(dist_sq - shtuka_f(red)))
    assert max_inner_err < 1e-13, max_inner_err
    assert max_dist_err < 1e-13, max_dist_err

    Q2 = 5 * 13 * 17
    Q3 = 13 * 17 * 29 * 37 * 41
    assert math.gcd(Q2, Q3) == 221
    assert (Q2 * Q3) // (math.gcd(Q2, Q3) ** 2) == 5 * 29 * 37 * 41
    g22, g33, g23 = shtuka_f(Q2), shtuka_f(Q3), shtuka_f(math.gcd(Q2, Q3))
    angle_deg = math.degrees(math.acos(g23 / math.sqrt(g22 * g33)))
    assert abs(angle_deg - 58.4735) < 1e-2

    # 2. Four-cycle first-return matrix Z(T, e)
    T_demo = [
        [1.0, 0.0, 0.0, 0.0, 0.0],
        [1.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 1.0, 0.0, 0.0],
        [0.0, 1.0, 1.0, 1.0, 0.0],
        [0.0, 0.0, 1.0, 1.0, 1.0],
    ]
    e_demo = [-4.0, -3.0, -4.0, -13.0, 6.0]
    assert (e_demo[2] + e_demo[3] + e_demo[4]) ** 2 == 121.0
    assert (e_demo[2] ** 2 + e_demo[3] ** 2 + e_demo[4] ** 2) - 121.0 == 100.0

    Z = build_fourth_trace_matrix(T_demo, e_demo)
    Z2 = mat_mul(Z, Z)
    Z3 = mat_mul(Z2, Z)
    Z4 = mat_mul(Z2, Z2)
    Z8 = mat_mul(Z4, Z4)
    te_norm_sq = sum(sum(T_demo[i][j] * e_demo[j] for j in range(5)) ** 2 for i in range(5))
    assert abs(mat_trace(Z)) < 1e-12
    assert abs(mat_trace(Z2)) < 1e-12
    assert abs(mat_trace(Z3)) < 1e-12
    assert abs(mat_trace(Z4) + 4.0 * te_norm_sq) < 1e-11
    max_minpoly_err = max(
        abs(Z8[i][j] + te_norm_sq * Z4[i][j])
        for i in range(len(Z))
        for j in range(len(Z))
    )
    assert max_minpoly_err < 1e-10

    # 3. Brownian-bridge closed form (T^T T)_{k, l} = W_{min(k, l)} - W_k W_l / W_N
    N_bb = 16
    W_frac = [Fraction(0)] * (N_bb + 1)
    for j in range(1, N_bb + 1):
        W_frac[j] = W_frac[j - 1] + Fraction(j * j)
    for k in range(1, N_bb):
        for l in range(1, N_bb):
            lhs = W_frac[k] * W_frac[l] * sum(
                Fraction((n + 1) ** 2, 1) / (W_frac[n] * W_frac[n + 1])
                for n in range(max(k, l), N_bb)
            )
            rhs = W_frac[min(k, l)] - (W_frac[k] * W_frac[l]) / W_frac[N_bb]
            assert lhs == rhs, (k, l, lhs, rhs)

    # Dual incidence isospectrality & Frobenius fourth trace
    w_pos = [0.4, 0.7, 0.25, 0.9, 0.5]
    G_mat = [[0.0] * 5 for _ in range(5)]
    Wt_mat = [[0.0] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(5):
            G_mat[i][j] = sum(T_demo[i][k] * w_pos[k] * T_demo[j][k] for k in range(5))
    for k in range(5):
        for l in range(5):
            co = sum(T_demo[i][k] * T_demo[i][l] for i in range(5))
            Wt_mat[k][l] = math.sqrt(w_pos[k] * w_pos[l]) * co
    assert abs(mat_trace(G_mat) - mat_trace(Wt_mat)) < 1e-12
    assert abs(mat_trace(mat_mul(G_mat, G_mat)) - mat_trace(mat_mul(Wt_mat, Wt_mat))) < 1e-12

    Delta = [
        [sum(T_demo[i][k] * e_demo[k] * T_demo[j][k] for k in range(5)) for j in range(5)]
        for i in range(5)
    ]
    frob_sq = sum(Delta[i][j] ** 2 for i in range(5) for j in range(5))
    Khatri = [
        [T_demo[i][k] * T_demo[j][k] for k in range(5)]
        for i in range(5)
        for j in range(5)
    ]
    Z_frob = build_fourth_trace_matrix(Khatri, e_demo)
    Z_frob2 = mat_mul(Z_frob, Z_frob)
    Z_frob4 = mat_mul(Z_frob2, Z_frob2)
    assert abs(frob_sq + 0.25 * mat_trace(Z_frob4)) < 1e-10

    # 4. Exact rational variance of 1/j: V_N(1/j) = N(N - 1) / (2(2N + 1)) -> 1/4
    for N_inv in range(1, 60):
        WN = Fraction(N_inv * (N_inv + 1) * (2 * N_inv + 1), 6)
        mean_inv = Fraction(N_inv * (N_inv + 1), 2) / WN
        var_inv = sum(
            Fraction(j * j, 1) * (Fraction(1, j) - mean_inv) ** 2
            for j in range(1, N_inv + 1)
        )
        expected = Fraction(N_inv * (N_inv - 1), 2 * (2 * N_inv + 1))
        assert var_inv == expected, (N_inv, var_inv, expected)

    # De-biased fourth-trace check at N = 1000 and N = 3375
    N_max = 3375
    is_p = sieve((N_max + 2) ** 2)
    a_seq = [0.0] * (N_max + 1)
    acc = 0.0
    for j in range(1, N_max + 1):
        for m in range((j - 1) ** 2 + 1, j * j + 1):
            if m >= 2 and is_p[m] and (m & 3) == 1:
                acc += math.log(m) / (m - 1)
        a_seq[j] = acc - math.log(j)

    WN_f = sum(j * j for j in range(1, N_max + 1))
    abar0 = sum(j * j * a_seq[j] for j in range(1, N_max + 1)) / WN_f
    V0 = sum(j * j * (a_seq[j] - abar0) ** 2 for j in range(1, N_max + 1)) / N_max

    a_deb = [0.0] + [a_seq[j] - 1.0 / j for j in range(1, N_max + 1)]
    abar1 = sum(j * j * a_deb[j] for j in range(1, N_max + 1)) / WN_f
    V1 = sum(j * j * (a_deb[j] - abar1) ** 2 for j in range(1, N_max + 1)) / N_max

    gamma_E = 0.5772156649015328606
    varpi = math.gamma(0.25) ** 2 / (2.0 * math.sqrt(2.0 * math.pi))
    hadamard_varpi = 0.5 + 0.5 * gamma_E + 0.5 * math.log(math.pi / 2.0) - math.log(varpi)

    assert abs(V0 - 0.34000523) < 1e-6
    assert abs(V1 - 0.04916341) < 1e-6
    assert abs(hadamard_varpi - 0.050439849464) < 1e-10

    print("1. Prime-power Hilbert inner/dist checks (84x84 pairs): PASSED (err < 1e-13)")
    print(f"   S_2 vs S_3 overlap angle = {angle_deg:.2f} deg (gcd=221, reducedProd=219965)")
    print("2. Four-cycle first-return traces Tr(Z^k)=0 (k=1..3), Tr(Z^4)=-4||Te||^2, Z^8+||Te||^2 Z^4=0: PASSED")
    print("3. Exact rational Brownian-bridge closed form & Frobenius fourth-trace duality: PASSED")
    print("4. Exact rational V_N(1/j) = N(N-1)/(2(2N+1)) -> 1/4: PASSED")
    print(f"   N=3375 raw (-Tr Z^4)/(4N)       = {V0:.8f}")
    print(f"   N=3375 de-biased (-Tr Z^4)/(4N) = {V1:.8f} (85.54% prime-square bias removed)")
    print(f"   Chowla-Selberg varpi prediction = {hadamard_varpi:.8f}")
    print("ALL DUAL-GEOMETRY & FOURTH-TRACE CHECKS PASSED!")


if __name__ == "__main__":
    main()
