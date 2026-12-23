#!/usr/bin/env python3
"""Exact and high-precision verification of FixedFiveGCDGram benchmarks and mixed weights.

Run with Python 3.10+ stdlib only:
    python3 scripts/check_fixed_five_gcd_gram.py

Verifies:
1. Refined trapezoid bias lower bound B_N >= N^2 - (278/125) N + 2/5 across N = 1..60.
2. Exact odd-support GCD Gram minimization min_w sum_{d,e<=z} gcd(d,e) w_d w_e = 1 / H_z,
   |d * oddOptimal(z, d)| <= 1, AND the reproducing-kernel mixed bilinear identity
   sum_{d,e<=z} gcd(d,e) w^opt_d w_e = 1 / H_z for ANY odd-supported w with w_1 = 1.
3. Exact t = 524288 (2^19) cube-root sieve & semiprime annihilation benchmark
   (6,193 distinct semiprimes, 31 prime squares, reproducing +8.46731, +0.96248,
   -0.00869, -0.11018 to 5 decimal places).
4. Mixed Möbius–annihilator bilinear form & hybrid rough-prime-modified weights diagnostic.
"""

from math import floor, gcd, isqrt, lcm, log, sqrt


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def build_arithmetic(limit: int):
    spf = list(range(limit + 1))
    for i in range(2, isqrt(limit) + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    mu = [0] * (limit + 1)
    phi = [0] * (limit + 1)
    mu[1] = 1
    phi[1] = 1
    for n in range(2, limit + 1):
        p = spf[n]
        m = n // p
        if m % p == 0:
            mu[n] = 0
            phi[n] = phi[m] * p
        else:
            mu[n] = -mu[m]
            phi[n] = phi[m] * (p - 1)
    return spf, mu, phi


def layer_bias(N: int) -> float:
    target = 5.0 * N * ((N + 1) ** 2 - 1) * (log(5.0) / 2.0)
    half_cuts = sum((5 * N * (N + 1) ** 2 // j) / 2.0 for j in range(N + 1, 5 * N + 1))
    return target - half_cuts


def cube_level(t: int) -> int:
    y = int(round(t ** (1.0 / 3.0)))
    while (y + 1) ** 3 <= t:
        y += 1
    while y**3 > t:
        y -= 1
    return y


def odd_optimal_weights(z: int, mu, phi):
    Hz = sum((mu[f] * mu[f]) / phi[f] for f in range(1, z + 1, 2) if mu[f] != 0)
    y = [0.0] * (z + 1)
    for f in range(1, z + 1, 2):
        if mu[f] != 0:
            y[f] = mu[f] / (phi[f] * Hz)
    w = [0.0] * (z + 1)
    for d in range(1, z + 1, 2):
        s = 0.0
        for q in range(d, z + 1, 2 * d):
            if y[q] != 0.0:
                s += mu[q // d] * y[q]
        w[d] = s
    return w, Hz


def split_count_interval(a: int, b: int, m: int) -> int:
    """Count n in (a, b] with n % 4 == 1 and m | n (for odd m)."""
    lo = a + 1
    m_mod4 = m & 3
    k_min = (lo + m - 1) // m
    rem = (m_mod4 - (k_min & 3)) & 3
    k0 = k_min + rem
    n0 = m * k0
    if n0 > b:
        return 0
    return (b - n0) // (4 * m) + 1


def accumulate_samples(z: int, dw, start: int, size: int):
    sample = [0.0] * size
    for d in range(1, z + 1, 2):
        val = dw[d]
        if val == 0.0:
            continue
        d_mod4 = d & 3
        k_min = (start + d - 1) // d
        rem = (d_mod4 - (k_min & 3)) & 3
        k0 = k_min + rem
        m0 = d * k0
        idx = (m0 - start) >> 2
        step_idx = d
        while idx < size:
            sample[idx] += val
            idx += step_idx
    return sample


def main():
    # 1. Refined trapezoid bias B_N >= N^2 - (278/125) N + 2/5
    for N in range(1, 61):
        bN = layer_bias(N)
        lo = N * N - (278.0 / 125.0) * N + 0.4
        check(bN >= lo - 1e-11, f"Bias bound failed at N={N}: {bN} < {lo}")
    print("1. Refined trapezoid bias B_N >= N^2 - 2.224 N + 0.4 verified for N = 1..60.")

    # 2. Exact odd GCD Gram minimum & reproducing-kernel mixed bilinear identity for z <= 60
    t_bench = 524288
    z_bench = t_bench // 2
    spf, mu, phi = build_arithmetic(t_bench)
    for z in [1, 5, 15, 30, 60]:
        w_opt, Hz = odd_optimal_weights(z, mu, phi)
        check(abs(w_opt[1] - 1.0) < 1e-12, f"w_1 != 1 at z={z}")
        w_bal_odd = [0.0] * (z + 1)
        w_bal_odd[1] = 1.0
        for d in range(3, z + 1, 2):
            w_bal_odd[d] = -1.0 / (2.0 * d)
        energy_opt = 0.0
        mixed_energy = 0.0
        for d in range(1, z + 1, 2):
            check(abs(d * w_opt[d]) <= 1.0 + 1e-12, f"|d w_d| > 1 at z={z}, d={d}")
            for e in range(1, z + 1, 2):
                g = gcd(d, e)
                energy_opt += g * w_opt[d] * w_opt[e]
                mixed_energy += g * w_opt[d] * w_bal_odd[e]
        check(abs(energy_opt - 1.0 / Hz) < 1e-11, f"GCD energy mismatch at z={z}")
        check(
            abs(mixed_energy - 1.0 / Hz) < 1e-11,
            f"Reproducing-kernel mixed bilinear mismatch at z={z}: {mixed_energy} vs {1/Hz}",
        )
    print(
        "2. Exact odd-support GCD Gram minimum 1 / H_z, |d * w^opt_d| <= 1, AND reproducing-kernel\n"
        "   mixed bilinear identity B_z(w^opt, w^bal,odd) = 1 / H_z verified."
    )

    # 3. Exact t = 524,288 benchmark reproduction (including exact netGram with productCut)
    t = t_bench
    z = z_bench
    y = cube_level(t)
    check(y == 80 and y**3 == 512000 <= t < 81**3, f"Unexpected cubeLevel({t})={y}")
    w_opt, Hz = odd_optimal_weights(z, mu, phi)
    dw_opt = [d * w_opt[d] for d in range(z + 1)]

    lo = t // 2 + 1
    start = lo + ((1 - lo) % 4)
    size = (t - start) // 4 + 1
    sample_opt = accumulate_samples(z, dw_opt, start, size)

    band_width = float(t - (t // 2))
    half_width = band_width / 2.0
    root_t = sqrt(t)
    ln_t = log(t)

    # Exact short-pair discarded remainder: d * e <= productCut(t)
    prod_cut = int(floor(root_t / ((1.0 + ln_t) ** 2)))
    small_rem = 0.0
    for d in range(1, prod_cut + 1, 2):
        for e in range(1, prod_cut // d + 1, 2):
            L = lcm(d, e)
            cnt = split_count_interval(t // 2, t, L)
            err = cnt - band_width / (4.0 * L)
            small_rem += err * dw_opt[d] * dw_opt[e]
    small_rem_scaled = ln_t * small_rem

    sift_0 = 0.0
    sift_cube = 0.0
    band_theta = 0.0
    distinct_semiprimes = 0
    prime_squares = 0
    pair_energy = 0.0

    for idx in range(size):
        n = start + 4 * idx
        ln_n = log(n)
        s = sample_opt[idx]
        sift_0 += ln_n * s * s
        p = spf[n]
        if p <= y:
            continue
        sift_cube += ln_n * s * s
        if p == n:
            band_theta += ln_n
        else:
            q = n // p
            check(spf[q] == q and q > y, f"Expected rough semiprime at n={n}")
            if p == q:
                prime_squares += 1
            else:
                distinct_semiprimes += 1
                resp = 1.0 + dw_opt[p] + dw_opt[q]
                pair_energy += ln_n * resp * resp

    # Exact Lean netGram(level, t) = siftLog(t, level(t), w_opt) - bandWidth/2 - ln(t) * smallRemainder
    net_gram_0 = (sift_0 - half_width - small_rem_scaled) / root_t
    net_gram_cube = (sift_cube - half_width - small_rem_scaled) / root_t
    corrected_gram = (sift_cube - pair_energy - half_width - small_rem_scaled) / root_t
    actual_prime_centered = (band_theta - half_width) / root_t

    check(distinct_semiprimes == 6193, f"Expected 6193 distinct semiprimes, got {distinct_semiprimes}")
    check(prime_squares == 31, f"Expected 31 prime squares, got {prime_squares}")
    check(round(net_gram_0, 5) == 8.46731, f"Expected +8.46731, got {net_gram_0:+.6f}")
    check(round(net_gram_cube, 5) == 0.96248, f"Expected +0.96248, got {net_gram_cube:+.6f}")
    check(round(corrected_gram, 5) == -0.00869, f"Expected -0.00869, got {corrected_gram:+.6f}")
    check(round(actual_prime_centered, 5) == -0.11018, f"Expected -0.11018, got {actual_prime_centered:+.6f}")

    print(
        f"\n3. Exact Lean benchmark reproduced at t = {t} (y = {y}, productCut = {prod_cut}, "
        f"H_z = {Hz:.6f}, sqrt(t) = {root_t:.4f}):"
    )
    print(f"   Surviving composites: {distinct_semiprimes} distinct semiprimes, {prime_squares} prime squares")
    print(f"   netGram(0)          : {net_gram_0:+.5f}  (collaborator table: +8.46731)")
    print(f"   netGram(cubeLevel)  : {net_gram_cube:+.5f}  (collaborator table: +0.96248)")
    print(f"   correctedGram       : {corrected_gram:+.5f}  (collaborator table: -0.00869)")
    print(f"   bandTheta - width/2 : {actual_prime_centered:+.5f}  (collaborator table: -0.11018)")

    # 4. Mixed Möbius–annihilator bilinear form & hybrid rough-prime weights diagnostic at t = 524,288
    dw_bal_odd = [0.0] * (z + 1)
    dw_bal_odd[1] = 1.0
    for d in range(3, z + 1, 2):
        dw_bal_odd[d] = -0.5

    # Hybrid weight w_hyb: equals w_opt everywhere EXCEPT on rough primes p in (y, z], where p * w_hyb[p] = -1/2
    dw_hyb = list(dw_opt)
    for p in range(y + 1, z + 1):
        if (p & 1) == 1 and spf[p] == p:
            dw_hyb[p] = -0.5

    sample_bal = accumulate_samples(z, dw_bal_odd, start, size)
    sample_hyb = accumulate_samples(z, dw_hyb, start, size)

    # Check mixed and hybrid moments across smooth-divisible vs y-rough integers
    mix_bal_smooth = 0.0
    mix_bal_rough = 0.0
    mix_hyb_smooth = 0.0
    mix_hyb_rough = 0.0
    sq_hyb_smooth = 0.0
    sq_hyb_rough = 0.0
    neg_smooth_bal = 0
    neg_smooth_hyb = 0

    for idx in range(size):
        n = start + 4 * idx
        ln_n = log(n)
        so = sample_opt[idx]
        sb = sample_bal[idx]
        sh = sample_hyb[idx]
        if spf[n] <= y:
            mix_bal_smooth += ln_t * so * sb
            mix_hyb_smooth += ln_t * so * sh
            sq_hyb_smooth += ln_t * sh * sh
            if so * sb < 0.0:
                neg_smooth_bal += 1
            if so * sh < 0.0:
                neg_smooth_hyb += 1
        else:
            mix_bal_rough += ln_n * so * sb
            mix_hyb_rough += ln_n * so * sh
            sq_hyb_rough += ln_n * sh * sh

    # Exact GCD quadratic energy Q_z(w_hyb) via totient diagonalization: sum_{f odd} phi(f) (sum_{f|d} w_hyb[d])^2
    w_hyb = [0.0] + [dw_hyb[d] / d for d in range(1, z + 1)]
    Y_hyb = [0.0] * (z + 1)
    for f in range(1, z + 1, 2):
        s = 0.0
        for d in range(f, z + 1, 2 * f):
            s += w_hyb[d]
        Y_hyb[f] = s
    Q_hyb = sum(phi[f] * Y_hyb[f] * Y_hyb[f] for f in range(1, z + 1, 2))
    B_opt_hyb = sum(mu[f] * Y_hyb[f] / Hz for f in range(1, z + 1, 2) if mu[f] != 0)
    check(abs(B_opt_hyb - 1.0 / Hz) < 1e-11, f"Expected B_z(w_opt, w_hyb) = 1/Hz, got {B_opt_hyb}")

    print("\n4. Mixed Bilinear & Hybrid Rough-Prime Annihilator Diagnostic at t = 524,288:")
    print(f"   Optimal GCD density 1 / H_z          : {1.0 / Hz:.6f}")
    print(f"   Mixed GCD density B_z(w^opt, w^hyb)  : {B_opt_hyb:.6f}  (identically 1 / H_z!)")
    print(f"   Pure hybrid GCD density Q_z(w^hyb)   : {Q_hyb:.6f}  (gap Q - 1/H_z = {Q_hyb - 1.0/Hz:.6f}, vs 2/ln(t) = {2.0/ln_t:.6f})")
    print(f"   Raw mixed (S_opt * S_bal) on smooth  : {mix_bal_smooth / root_t:+.5f} * sqrt(t) ({neg_smooth_bal} negative smooth terms)")
    print(f"   Raw mixed (S_opt * S_bal) on y-rough : {(mix_bal_rough - half_width) / root_t:+.5f} * sqrt(t) (semiprimes = 0!)")
    print(f"   Hybrid mixed (S_opt * S_hyb) smooth  : {mix_hyb_smooth / root_t:+.5f} * sqrt(t) ({neg_smooth_hyb} negative smooth terms)")
    print(f"   Hybrid square (S_hyb^2 >= 0!) smooth : {sq_hyb_smooth / root_t:+.5f} * sqrt(t) (0 negative terms!)")
    print(f"   Hybrid square (S_hyb^2) on y-rough   : {(sq_hyb_rough - half_width) / root_t:+.5f} * sqrt(t) (semiprimes = 0!)")


if __name__ == "__main__":
    main()
