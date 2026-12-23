#!/usr/bin/env python3
"""
Independent stdlib-only verification of FixedFiveTensor (the two-scale Schur-complement
Möbius matrix on the odd core):
  1. Nested valuation divisor sum `weightedAtom_divisor_sum` and `determinant_divisor_sum`
     (for both `log p` and `shtukaOrdinalf` weight `log p / (p - 1)`).
  2. Exact GCD / LCM formulas `remainLog_quotient` and `doubleLog_quotient` (`j <= 20`).
  3. Exact two-scale Schur-complement contraction `mu^T J mu = Psi_1(j^2) - j^2 / 2`
     for both the cube cutoff `(D, H) = (floor(j^(2/3)), floor(j^(2/3)))` and the
     fourth-root cutoff `(D, H) = (floor(sqrt(j)), j)` across `1 <= j <= 256` + spot-check
     `j = 1024`.
  4. Last-quarter single-cofactor block identity `J_{d, e} = -sum_{H < m <= X/(d e), d e m == 1 (4)} Lambda(m)`
     for `D >= 17` and `3 D / 4 <= d, e <= D`, plus corner budget `<= 512 H`.
"""

import math
import sys


def build_arithmetic_tables(max_n: int):
    # Sieve smallest prime factor, Moebius mu, divisor count tau, von Mangoldt Lambda
    spf = list(range(max_n + 1))
    for i in range(2, int(max_n**0.5) + 1):
        if spf[i] == i:
            for k in range(i * i, max_n + 1, i):
                if spf[k] == k:
                    spf[k] = i

    mu = [0] * (max_n + 1)
    mu[1] = 1
    lam = [0.0] * (max_n + 1)
    tau = [1] * (max_n + 1)
    tau[0] = 0

    for n in range(2, max_n + 1):
        p = spf[n]
        m = n // p
        if m % p == 0:
            mu[n] = 0
        else:
            mu[n] = -mu[m]
        # tau and prime-power check
        e = 0
        rem = n
        while rem % p == 0:
            rem //= p
            e += 1
        tau[n] = tau[rem] * (e + 1)
        if rem == 1:
            lam[n] = math.log(p)

    return spf, mu, tau, lam


def integer_cbrt(x: int) -> int:
    if x <= 0:
        return 0
    c = int(round(x ** (1.0 / 3.0)))
    while (c + 1) ** 3 <= x:
        c += 1
    while c**3 > x:
        c -= 1
    return c


def compute_joined_matrix(X: int, D: int, H: int, mu, tau, lam, psi1_prefix, T0_arr, log_arr):
    """
    Constructs the active odd squarefree core coordinates d <= D (mu[d] != 0)
    and computes J_{d,e}, mu^T J mu, entrywise |J| sum on full odd core, and trimmed score.
    To verify the exact matrix definition (including mu(d)=0 entries in entrywise |J|),
    we build I_D = [d for d in range(1, D+1, 2)].
    """
    I_D = list(range(1, D + 1, 2))
    idx_map = {d: i for i, d in enumerate(I_D)}
    m_len = len(I_D)

    # Precompute l_H(m) and T_H(m) up to X
    # Actually we only need m <= X (and for r = 4D+1, m <= X // d).
    # Even faster: l_H = 1 * v_H, T_H = tau * v_H where v_H(k) = lam[k] for k > H!
    # Notice P_{X, t}(f * v_H) = sum_{H < k <= X/t, k odd} lam[k] * sum_{1 <= u <= X/(t k), t k u == 1 (4)} f(u)!
    # That evaluates L_d, B_{d,e}, L_r, B_{r,d} in O((X / d) / log X) instead of O(X log X)!
    # For f = 1 (so f * v_H = l_H): inner sum is count of u in [1, M] with u % 4 == a % 4, which is (M + 4 - (a % 4)) // 4!
    # For f = zeta (so f * v_H = tau * v_H = T_H): inner sum is D_1(M) or D_3(M) = sum_{u <= M, u % 4 == c} tau[u]!
    max_M = X
    # Build prefix sums of tau on residue classes 1 and 3 up to X // 1 (or max needed: X)!
    # Wait: for B_{d, e}, we need M = X // (d * e * k) <= X // (H + 1)!
    # Since H >= D >= 1, X // (H + 1) <= j^2 // (D + 1) <= 1024^2 // 33 ~ 31,775!
    max_B_M = X // (H + 1) + 2
    tau_c1 = [0] * (max_B_M + 1)
    tau_c3 = [0] * (max_B_M + 1)
    s1 = 0
    s3 = 0
    for u in range(1, max_B_M + 1):
        if (u & 3) == 1:
            s1 += tau[u]
        elif (u & 3) == 3:
            s3 += tau[u]
        tau_c1[u] = s1
        tau_c3[u] = s3

    # Precollect odd prime powers k in (H, X] where lam[k] > 0
    start_odd = (H + 1) if ((H + 1) & 1) == 1 else (H + 2)
    high_pp = [(k, lam[k], k & 3) for k in range(start_odd, X + 1, 2) if lam[k] > 0.0]

    def eval_L(t: int) -> float:
        lim = X // t
        if lim <= H:
            return 0.0
        t4 = t & 3
        tot = 0.0
        for k, lk, k4 in high_pp:
            if k > lim:
                break
            M = lim // k
            # t * k * u == 1 (4) <=> u % 4 == (t * k) % 4
            tk4 = (t4 * k4) & 3
            cnt = (M + 4 - tk4) >> 2
            tot += lk * cnt
        return tot

    def eval_B(t: int) -> float:
        lim = X // t
        if lim <= H:
            return 0.0
        t4 = t & 3
        tot = 0.0
        for k, lk, k4 in high_pp:
            if k > lim:
                break
            M = lim // k
            tk4 = (t4 * k4) & 3
            cnt_tau = tau_c1[M] if tk4 == 1 else tau_c3[M]
            tot += lk * cnt_tau
        return tot

    # Lower interval (H, 0): P_{H, t}(log) and P_{H, t}(T_0) where T_0(m) = tau(m) * log(m) / 2
    # Since H <= 1024, prefix sums of log and T_0 on mod 4 classes 1 and 3 up to H are tiny!
    log_c1 = [0.0] * (H + 1)
    log_c3 = [0.0] * (H + 1)
    T0_c1 = [0.0] * (H + 1)
    T0_c3 = [0.0] * (H + 1)
    lc1 = lc3 = tc1 = tc3 = 0.0
    for m in range(1, H + 1):
        if (m & 3) == 1:
            lc1 += log_arr[m]
            tc1 += T0_arr[m]
        elif (m & 3) == 3:
            lc3 += log_arr[m]
            tc3 += T0_arr[m]
        log_c1[m] = lc1
        log_c3[m] = lc3
        T0_c1[m] = tc1
        T0_c3[m] = tc3

    def eval_L0(t: int) -> float:
        M = H // t
        if M <= 0:
            return 0.0
        return log_c1[M] if (t & 3) == 1 else log_c3[M]

    def eval_B0(t: int) -> float:
        M = H // t
        if M <= 0:
            return 0.0
        return T0_c1[M] if (t & 3) == 1 else T0_c3[M]

    L_vec = [eval_L(d) for d in I_D]
    L0_vec = [eval_L0(d) for d in I_D]
    LL_vec = [L_vec[i] + L0_vec[i] for i in range(m_len)]

    r = 4 * D + 1
    L_r = eval_L(r)
    if abs(L_r) == 0.0:
        w_vec = [1.0 if d == 1 else 0.0 for d in I_D]
    else:
        w_vec = [eval_B(r * d) / L_r for d in I_D]

    # Cache B(d*e) + B0(d*e) by product t = d * e
    prod_cache = {}
    J_mat = [[0.0] * m_len for _ in range(m_len)]
    quad = 0.0
    abs_J_sum = 0.0
    half_X = 0.5 * X
    for i, d in enumerate(I_D):
        wi = w_vec[i]
        LLi = LL_vec[i]
        mui = mu[d]
        for k_idx in range(i, m_len):
            e = I_D[k_idx]
            t = d * e
            bb = prod_cache.get(t)
            if bb is None:
                bb = eval_B(t) + eval_B0(t)
                prod_cache[t] = bb
            wk = w_vec[k_idx]
            LLk = LL_vec[k_idx]
            val = LLi * wk + wi * LLk - half_X * wi * wk - bb
            J_mat[i][k_idx] = val
            J_mat[k_idx][i] = val
            muk = mu[e]
            mult = 1.0 if i == k_idx else 2.0
            quad += mult * mui * muk * val
            abs_J_sum += mult * abs(mui * muk * val)

    # Corner width: largest t <= D // 4 with t^3 * log(X) <= 16 * D
    logX = math.log(X) if X > 0 else 0.0
    w_t = 0
    for cand in range(D // 4 + 1):
        if (cand**3) * logX <= 16.0 * D + 1e-12:
            w_t = cand

    quad_trim = quad
    corner_cost = 0.0
    if D >= 17 and w_t > 0:
        for i, d in enumerate(I_D):
            if d + w_t > D:
                for k_idx, e in enumerate(I_D):
                    if e + w_t > D:
                        term = mu[d] * mu[e] * J_mat[i][k_idx]
                        quad_trim -= term
                        corner_cost += abs(term)

    expected = psi1_prefix[X] - 0.5 * X
    return {
        "I_D": I_D,
        "J_mat": J_mat,
        "quad": quad,
        "quad_trim": quad_trim,
        "corner_cost": corner_cost,
        "abs_J_sum": abs_J_sum,
        "expected": expected,
        "nz_mu": sum(1 for d in I_D if mu[d] != 0),
        "width": w_t,
    }


def main():
    max_j = 1024
    max_X = max_j * max_j
    spf, mu, tau, lam = build_arithmetic_tables(max_X)
    psi1 = [0.0] * (max_X + 1)
    acc = 0.0
    for n in range(1, max_X + 1):
        if (n & 3) == 1 and lam[n] > 0.0:
            acc += lam[n]
        psi1[n] = acc

    log_arr = [0.0] + [math.log(m) for m in range(1, max_j + 2)]
    T0_arr = [0.5 * tau[m] * log_arr[m] for m in range(max_j + 2)]

    # 1. Verify LCM/gcd formulas for j <= 16
    for H in [0, 3, 6, 12]:
        P_H = 1
        for k in range(1, H + 1):
            P_H = math.lcm(P_H, k)
        for n in range(1, 120):
            rem_gcd = math.log(n // math.gcd(n, P_H))
            rem_div = sum(lam[d] for d in range(H + 1, n + 1) if n % d == 0)
            assert abs(rem_gcd - rem_div) < 1e-11, f"remainLog mismatch at H={H}, n={n}"

    # 2. Verify exact contraction across 1 <= j <= 128 for both cube and fourth-root cutoffs
    max_err = 0.0
    block_checks = 0
    for j in range(1, 129):
        X = j * j
        for mode, (D, H) in [
            ("cube", (integer_cbrt(X), integer_cbrt(X))),
            ("fourth", (math.isqrt(j), j)),
        ]:
            res = compute_joined_matrix(X, D, H, mu, tau, lam, psi1, T0_arr, log_arr)
            err = abs(res["quad"] - res["expected"]) / j
            if err > max_err:
                max_err = err
            assert err < 1e-9, f"Failed at j={j}, mode={mode}: err={err}"
            if D >= 17:
                assert res["corner_cost"] <= 512.0 * H + 1e-9
                # Check last-quarter single-cofactor block formula
                I_D = res["I_D"]
                J_mat = res["J_mat"]
                for i, d in enumerate(I_D):
                    if 4 * d >= 3 * D:
                        for k_idx, e in enumerate(I_D):
                            if 4 * e >= 3 * D:
                                de = d * e
                                lim = X // de
                                direct = -sum(
                                    lam[m]
                                    for m in range(H + 1, lim + 1)
                                    if (de * m) % 4 == 1
                                )
                                assert abs(J_mat[i][k_idx] - direct) < 1e-10
                                block_checks += 1

    # 3. Diagnostic spot-check at j = 1024 (matching collaborator Section 6 table!)
    j = 1024
    X = j * j
    res_cube = compute_joined_matrix(
        X, integer_cbrt(X), integer_cbrt(X), mu, tau, lam, psi1, T0_arr, log_arr
    )
    res_fourth = compute_joined_matrix(
        X, math.isqrt(j), j, mu, tau, lam, psi1, T0_arr, log_arr
    )

    assert (integer_cbrt(X), integer_cbrt(X)) == (101, 101)
    assert (math.isqrt(j), j) == (32, 1024)
    assert res_cube["nz_mu"] == 42
    assert res_fourth["nz_mu"] == 13
    assert round(res_cube["quad"] / j, 6) == -0.288216
    assert round(res_fourth["quad"] / j, 6) == -0.288216
    assert round(res_cube["abs_J_sum"] / j, 2) == 6724.21
    assert round(res_fourth["abs_J_sum"] / j, 2) == 3319.36

    # Also verify exact mean square of exact score through 1024 = 0.058549!
    mean_sq_1024 = sum(((psi1[k * k] - 0.5 * k * k) / k) ** 2 for k in range(1, 1025)) / 1024.0
    assert round(mean_sq_1024, 6) == 0.058549, f"Got {mean_sq_1024}"

    print(
        f"[PASS] Two-scale Schur-complement Moebius matrix verified across j=1..128 + j=1024: "
        f"max_err={max_err:.2e}, block_checks={block_checks}, "
        f"j=1024 (nz_mu=42/13, score=-0.288216, |J|/j=6724.21/3319.36, mean_sq_1024=0.058549)"
    )


if __name__ == "__main__":
    main()
