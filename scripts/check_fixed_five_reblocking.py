#!/usr/bin/env python3
"""Finite tests of the fixed-five CRT packing, flat lift and digit-lane pool.

Run with Python 3.10+ and the standard library:
    python3 check_fixed_five_reblocking.py 15 108

Weights are assigned without a prime list. A separate validation pass uses
a sieve. Repeated rows have identical payloads on distinct private lanes, so
integer multiplicities suffice to compute ranks, moments and seed energies.
The checks concern the specified n only. No uniform bound is inferred.
"""

from argparse import ArgumentParser
from decimal import Decimal, localcontext
from heapq import heappop, heappush
from math import factorial, gcd, isqrt

SCALE = 10**40


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def log_bounds(x):
    """Integer lower and upper bounds for SCALE * log(x).

    Decimal.ln is correctly rounded to nearest. Its two adjacent decimal
    numbers therefore enclose the true value. Convert outwards with integers.
    """
    with localcontext() as ctx:
        ctx.prec = 60
        value = Decimal(x).ln()
        a, b = value.next_minus().as_integer_ratio()
        c, d = value.next_plus().as_integer_ratio()
    return a * SCALE // b, -((-c * SCALE) // d)


def fmt(interval, places=16):
    """Closed interval, with both displayed endpoints rounded outwards."""
    lo, hi = interval
    check(lo <= hi, "reversed interval")
    unit = SCALE // 10**places
    left, right = lo // unit, -((-hi) // unit)

    def show(a):
        whole, frac = divmod(abs(a), 10**places)
        return f"{'-' if a < 0 else ''}{whole}.{frac:0{places}d}"

    return f"[{show(left)}, {show(right)}]"


def times(interval, n, d=1):
    """Outward scaling by n/d for n >= 0 and d > 0."""
    a, b = interval
    return a * n // d, -((-b * n) // d)


def plus(left, right):
    return left[0] + right[0], left[1] + right[1]


def minus(left, right):
    return left[0] - right[1], left[1] - right[0]


def pack(X, k, r):
    """Return active weights and (D, multiplicity) groups of rows.

    At each modulus, pop the lightest rows first. Return the newly weighted
    rows to the heap only after all distinct rows for this modulus are chosen.
    An inactive ticket has weight one, so its assignment has no effect.
    """
    F = factorial(X)**2
    active = []
    heap = [(1, r)]
    for d in range(X + 1, 5 * X + 1):
        if gcd(d, 6) != 1 or d % 4 != 1 or gcd(F, d) != 1:
            continue
        active.append(d)
        needed = k * r // d + 1
        check(needed <= r, "too many slots requested")
        changed = []
        while needed:
            load, count = heappop(heap)
            take = min(needed, count)
            changed.append((load * d, take))
            if take < count:
                heappush(heap, (load, count - take))
            needed -= take
        for group in changed:
            heappush(heap, group)
    return active, sorted(heap)


def sieve_shell(X):
    """Independent reference used only after construction."""
    top = 5 * X
    mask = bytearray([1]) * (top + 1)
    mask[:2] = bytes(2)
    for p in range(2, isqrt(top) + 1):
        if mask[p]:
            mask[p * p::p] = bytes((top - p * p) // p + 1)
    return [p for p in range(X + 1, top + 1) if mask[p] and p % 4 == 1]


def lane_powers(T):
    """Multiply by 2+i and 2-i on lane j for the first j pairs.

    These factors have squared norm five. Locked lanes use one. The final
    fold sums T+1 lanes into one coordinate, so its squared norm is T+1.
    """
    powers = []
    for j in range(T + 1):
        a, b = 1, 0
        for _ in range(j):
            a, b = 2 * a - b, a + 2 * b
            a, b = 2 * a + b, 2 * b - a
        check((a, b) == (5**j, 0), "Gaussian pair mismatch")
        powers.append(a)
    return powers


def lift(groups, r, T):
    """Compute one output per distinct D, with exact trace moments."""
    B = groups[-1][0]
    threshold = 8 * r * B
    powers = lane_powers(T)
    flat = []
    max_energy = trace = trace2 = 0
    for D, count in groups:
        E = (threshold // D + 1) * D
        check(threshold < E <= threshold + B and E % D == 0, "flat lift")
        digits = [(E // p) % 5 for p in powers[:-1]] + [E // powers[-1]]
        check(sum(a * p for a, p in zip(digits, powers)) == E, "digit fold")
        energy = sum(a * a for a in digits)
        check(energy <= 16 * T + (E // powers[-1])**2, "seed energy")
        max_energy = max(max_energy, energy)
        trace += count * E**2
        trace2 += count * E**4
        flat.append((E, count))
    gap = trace**2 - (r - 1) * trace2
    check(gap > 0, "strict dispersion failed")
    return flat, max_energy, gap


def check_ranks(groups, flat, primes, k, r):
    """Each output row has one positive integer on its private column.

    At both Gaussian factors above p, rank is r minus the number of rows
    with p dividing E. Divide the D values by their required factors as
    well, to check the full factorization without forming a giant product.
    """
    residual = [D for D, _ in groups]
    mass = credit = (0, 0)
    ranks = []
    for p in primes:
        assigned = 0
        for i, (D, count) in enumerate(groups):
            if D % p == 0:
                assigned += count
                residual[i] //= p
        zeros = sum(count for E, count in flat if E % p == 0)
        check(assigned == k * r // p + 1, f"packing count at {p}")
        check(assigned <= zeros <= r, f"rank drop at {p}")
        check(zeros * p * p >= k * r * (p - 1), f"slope at {p}")
        ranks.append(r - zeros)
        lp = log_bounds(p)
        mass = plus(mass, times(lp, p - 1, p * p))
        credit = plus(credit, times(lp, zeros, r))
    check(all(z == 1 for z in residual), "unexpected factor in D")
    check(credit[0] >= k * mass[1], "codimension credit below target")
    return ranks, mass, credit


def run(n):
    check(n >= 5, "n must be at least 5")
    k, u = 1, 0
    while 5 * k <= n:
        k *= 5
        u += 1
    X, r = n**2, n**3
    T = (k - 1) // 2 - u
    width = r * (T + 1)
    padding = k - 2 * T - 1
    step_sq = 5**(2 * T) * (T + 1)
    check(T >= 0 and padding == 2 * u, "step schedule")
    check(step_sq <= 5**k, "spectral budget before rebate")
    active, groups = pack(X, k, r)
    check(sum(c for _, c in groups) == r, "row count")
    check(groups[-1][0] <= 5 * X * groups[0][0], "packing balance")
    flat, energy, gap = lift(groups, r, T)
    primes = sieve_shell(X)
    check(active == primes, "projector disagrees with sieve")
    ranks, mass, credit = check_ranks(groups, flat, primes, k, r)
    q_rank = sum(c for E, c in flat if E % 5)
    excess = minus(mass, times(log_bounds(5), 1, 2))
    amplified = times(excess, k)
    log_seed = times(log_bounds(energy), 1, 2)
    allowed = plus(log_bounds(1000 * n**12), amplified)
    if excess[0] > 0:
        check(log_seed[1] <= allowed[0], "seed above stated positive-excess bound")
    elif excess[1] >= 0:
        raise ArithmeticError("could not determine the sign of the shell excess")

    print(f"n={n}  X={X}  k={k}  u={u}  T={T}  identity padding={padding}")
    print(f"  rank={r}  width={width}  row groups={len(groups)}  shell size={len(active)}")
    print(f"  min D={groups[0][0]}  max D={groups[-1][0]}")
    print(f"  max seed norm squared={energy}  log H={fmt(log_seed)}")
    print(f"  trace(Q)^2 - (r-1) trace(Q^2)={gap}")
    if ranks:
        print(f"  both shell ranks range from {min(ranks)} to {max(ranks)}  base rank={q_rank}")
    print(f"  shell excess={fmt(excess)}  amplified excess={fmt(amplified)}")
    print(f"  slope target={fmt(times(mass, k))}  credit={fmt(credit)}")
    print(f"  squared spectral product={step_sq} <= {5**k} (before rebate)")
    if excess[0] > 0:
        print(f"  log seed allowance={fmt(allowed)}")
    else:
        print("  Nonpositive excess. The positive-excess seed bound is inapplicable.")
    print("  Finite checks passed.\n")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int, default=[15, 108], help="integers at least 5")
    args = parser.parse_args()
    for n in args.n:
        run(n)
