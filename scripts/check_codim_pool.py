#!/usr/bin/env python3
"""Finite Gaussian pool tests. Python 3.10+, standard library only.

Run with python3 check_codim_pool.py. All matrix and rank computations use
integers. Logarithmic inequalities use rational enclosures, with decimal
rounding only for display. The matrix rules take no shell prime lists. Use --expand for a second
check that materializes the 228-row design at full size.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
from argparse import ArgumentParser


def check(condition, message):
    if not condition:
        raise AssertionError(message)


# Gaussian entries are (real, imaginary) integer pairs.
Z, E, I = (0, 0), (1, 0), (0, 1)


def bar(x):
    return (x[0], -x[1])


def norm(x):
    return x[0]**2 + x[1]**2


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c - b*d, a*d + b*c)


def mat(m, n, f):
    return [[f(i, j) for j in range(n)] for i in range(m)]


def eye(n):
    return mat(n, n, lambda i, j: E if i == j else Z)


def transpose(a):
    return list(map(list, zip(*a)))


def conj(a):
    return [[bar(x) for x in row] for row in a]


def adj(a):
    return transpose(conj(a))


def product(a, b):
    check(len(a[0]) == len(b), "incompatible matrix dimensions")
    out = [[Z] * len(b[0]) for _ in a]
    nz = [[(j, y) for j, y in enumerate(row) if y != Z] for row in b]
    for i, row in enumerate(a):
        for t, x in enumerate(row):
            if x != Z:
                for j, y in nz[t]:
                    re, im = out[i][j]
                    u, v = mul(x, y)
                    out[i][j] = (re + u, im + v)
    return out


def block(*blocks):
    m, n = sum(map(len, blocks)), sum(len(b[0]) for b in blocks)
    a = [[Z] * n for _ in range(m)]
    i = j = 0
    for b in blocks:
        w = len(b[0])
        for row in b:
            check(len(row) == w, "ragged array")
            a[i][j:j+w] = row
            i += 1
        j += w
    return a


def step_bound(g):
    # In these examples one of g*g^* and g^**g is diagonal.
    h = product(g, adj(g)) if len(g) <= len(g[0]) else product(adj(g), g)
    for i, row in enumerate(h):
        for j, z in enumerate(row):
            check(z == Z or (i == j and z[1] == 0 and z[0] > 0),
                  "this test requires a diagonal Gram certificate")
    return max(row[i][0] for i, row in enumerate(h))


def moments(a):
    h = product(a, adj(a))
    tr = sum(row[i][0] for i, row in enumerate(h))
    tr2 = sum(norm(z) for row in h for z in row)
    return tr, tr2


def split_shell(x, q):
    return [p for p in range(x+1, q*x+1)
            if p % 4 == 1 and all(p % d for d in range(2, isqrt(p)+1))]


def rank_mod(a, p, root):
    check((root**2+1) % p == 0, "invalid image of i")
    b = [[(u + root*v) % p for u, v in row] for row in a]
    r = 0
    for j in range(len(b[0])):
        t = next((i for i in range(r, len(b)) if b[i][j]), None)
        if t is None:
            continue
        b[t], b[r] = b[r], b[t]
        inv = pow(b[r][j], -1, p)
        for i in range(r+1, len(b)):
            if b[i][j]:
                c = b[i][j] * inv % p
                b[i][j:] = [(x - c*y) % p for x, y in zip(b[i][j:], b[r][j:])]
        r += 1
        if r == len(b):
            break
    return r


@lru_cache(None)
def split_factor(p):
    """Select x+iy with x > y > 0 of norm p, for each split odd prime."""
    for y in range(1, isqrt(p//2)+1):
        x = isqrt(p-y*y)
        if x*x + y*y == p:
            return x, y
    raise ValueError("expected an odd split prime")


def ranks(a, p):
    # In order: reduction at x+iy, then x-iy. Here i maps to -x/y or x/y.
    x, y = split_factor(p)
    t = -x*pow(y, -1, p) % p
    return rank_mod(a, p, t), rank_mod(a, p, -t)


# Rational lower and upper bounds for a real quantity.
@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __add__(self, b):
        return Interval(self.lo+b.lo, self.hi+b.hi)

    def __sub__(self, b):
        return Interval(self.lo-b.hi, self.hi-b.lo)

    def __mul__(self, c):
        check(c >= 0, "only nonnegative multipliers used")
        return Interval(self.lo*c, self.hi*c)

    def __str__(self):
        check(self.hi-self.lo < F(1, 10**16), "log interval too wide")
        return f"{float((self.lo+self.hi)/2):.10f}"


ZERO = Interval(F(0), F(0))


def twice_atanh(t, n=22):
    # Bound all denominators in the omitted tail by the first omitted one.
    check(0 <= t <= F(1, 3), "range reduction")
    s = sum(2*t**(2*j+1)/(2*j+1) for j in range(n))
    tail = 2*t**(2*n+1)/((2*n+1)*(1-t*t))
    return Interval(s, s+tail)


@lru_cache(None)
def log_int(a):
    check(a >= 1, "positive arguments only")
    h = a.bit_length()-1
    return twice_atanh(F(1, 3))*h + twice_atanh(F(a-2**h, a+2**h))


# Matrix constructors. None needs a primality test or the target primes.
def paley5():
    def entry(i, j):
        if i == j:
            return Z
        if i == 0 or j == 0:
            return E
        return (1 if pow((i-j) % 5, 2, 5) == 1 else -1, 0)
    return mat(6, 6, entry)


def differences(q, x):
    # All six edge differences in every group of four. Drop the DC mode.
    n = 1
    while n <= q*x:
        n *= 4
    edges = list(combinations(range(4), 2))
    seed = mat(len(edges), 4, lambda t, j: (int(edges[t][0] == j)
                                            - int(edges[t][1] == j), 0))
    f = mat(3, 4, lambda i, j: (E, I, (-1, 0), (0, -1))[((i+1)*j) % 4])
    check(q == 5 and n % 8 == 0, "toy dimensions")
    return (block(*([seed]*(n//4))),
            [block(*([f]*(n//4))), block(*([paley5()]*(n//8)))], 3*n//4)


def shear(q, x):
    # Cyclic coordinates (a,b,c). Update b+i*c by (2-i)*a^2.
    d = 1
    while d**3 < q*x:
        d += 1
    n = d**3

    def image(j):
        a, rem = divmod(j, d*d)
        b, c = divmod(rem, d)
        return (a*d+(b+2*a*a) % d)*d+(c-a*a) % d

    g0 = mat(n, n, lambda i, j: E if i == image(j) else Z)
    check(q == 5 and n == 27, "toy dimensions")
    g1 = block(*([paley5()]*(n//6)), eye(n % 6))
    return eye(n), [g0, g1], n-1


def two_steps(q, x):
    # Stack [(1+i)Id, (1+i)Id, Id] vertically. W is horizontal.
    check(q == 5, "this toy uses the base prime 5")
    m = isqrt(q*x)
    v = mat(6, 2, lambda i, j: ((1, 1) if i < 4 else E) if i % 2 == j else Z)

    def w_entry(i, j):
        same = i == j % 2
        if j < 2:
            return (0, -1) if same else E
        if j < 4:
            return Z if same else (1, 1)
        return E if same else Z

    w = mat(2, 6, w_entry)
    return eye(4*m), [block(*([g, conj(g)]*m)) for g in (v, w)], 4*m


def cm_chain(alpha, u):
    # Odd prime q. The central lane uses one more alpha than its conjugate.
    q, a, b = norm(alpha), alpha, bar(alpha)
    k, h = q**u, (q-1)//2
    check(q % 2 == 1 and k >= 3, "odd base and at least three steps")
    steps = [[[E] for _ in range(q)]]
    for t in range(1, k-1):
        lanes = [a]*h + [a if t <= (k-1)//2 else b] + [b]*h
        steps.append(mat(q, q, lambda i, j: lanes[i] if i == j else Z))
    steps.append([[E]*(h+1) + [(-1, 0)]*h])
    return eye(1), steps, 1


def five_step_swap(alpha, x):
    # One 2-D input, expanded into q copies. The first (q+1)/2 copies
    # return directly and the rest return with their coordinates swapped.
    q = norm(alpha)
    check(q == 5, "the displayed five-step experiment is at q=5")
    a, b = alpha, bar(alpha)
    v = mat(2*q, 2, lambda i, j: E if i % 2 == j else Z)
    def diagonal(cut):
        return mat(2*q, 2*q, lambda i, j:
                   (a if i//2 < cut else b) if i == j else Z)
    w = mat(2, 2*q, lambda i, j:
            E if i == ((j % 2) ^ int(j//2 >= (q+1)//2)) else Z)
    gs = [v, diagonal(q-1), diagonal(q-1), diagonal((q-1)//2), w]
    copies = (x + 3)//4
    # Return one paired block, plus multiplicity for the exact direct sum.
    return (eye(4), [block(g, conj(g)) for g in gs], 4), copies


def audit(label, data, x, q, expect_slope, copies=1, deficit=F(0), margin=None):
    seed, steps, r = data
    k = len(steps)
    h2 = max(sum(norm(z) for z in row) for row in seed)
    check(h2 >= 1 and r >= 1, "nondegeneracy")
    a, bounds = seed, []
    for step in steps:
        bounds.append(step_bound(step))
        a = product(a, transpose(step))  # plain transpose, not adjoint
    tr, tr2 = moments(a)
    # Direct sums multiply ranks and both traces by copies. The operator
    # bound and the maximum seed row norm are unchanged.
    r, tr, tr2 = r*copies, tr*copies, tr2*copies
    slack = tr*tr - (r-1)*tr2
    check(slack > 0, label+" dispersion")
    shell = split_shell(x, q)
    check(shell and min(shell) > k, "nonempty admissible prime set")
    rr = {p: tuple(v*copies for v in ranks(a, p)) for p in [q]+shell}

    def gain(p):
        d = sum(max(0, r-s) for s in rr[p])
        return log_int(p)*F(d, 2*r)

    target = sum((log_int(p)*F(k*(p-1), p*p) for p in shell), ZERO)
    credit = sum((gain(p) for p in shell), ZERO)
    cost = sum((log_int(d)*F(1, 2) for d in bounds), ZERO)
    cap = log_int(q)*F(k, 2)
    # For these designs prod Lambda <= q^k, an exact, stronger test.
    prod_bound = 1
    for d in bounds:
        prod_bound *= d
    check(prod_bound <= q**k, label+" spectrum")
    if margin is not None:
        check(margin > 0 and (target-cap).lo >= k*margin, "positive calibration")
        check(all(p > q for p in shell), "window primes above q")
    difference = credit-target + Interval(deficit, deficit)
    check(difference.lo > 0 if expect_slope else difference.hi < 0,
          label+" sign of slope comparison was not certified")
    if expect_slope:
        check(h2 == 1, "declared error equals total loss with unit seeds")
    print(f"\n{label}  q={q}, X={x}, k={k}, N={copies*len(seed)}, r={r}, H^2={h2}")
    print(f"  widths={[copies*len(seed[0])]+[copies*len(g) for g in steps]}, Lambda={bounds}")
    print(f"  Tr Q={tr}, Tr Q^2={tr2}, strict slack={slack}")
    print(f"  full shell size={len(shell)}, base ranks={rr[q]}")
    drops = {p: rr[p] for p in shell if min(rr[p]) < r}
    print(f"  ranks with positive shell credit {drops}")
    print(f"  target={target}, shell credit={credit}, base credit={gain(q)}")
    print(f"  step cost={cost}, cap={cap}, target - cap={target-cap}")
    print(f"  errors ({deficit}, 0), slope slack={difference}",
          "PASS" if expect_slope else "FAIL (expected)")
    return a, rr, (tr, tr2)


def sharp_rotation(x, q):
    # A scale-dependent real 2x2 step and identity padding, before any
    # enumeration of the shell. For this check u = 1.
    t = 2*x
    g = [[(t, 0), E], [(-1, 0), (t, 0)]]
    steps = [g] + [eye(2) for _ in range(q-1)]
    a = eye(2)
    for j, step in enumerate(steps):
        check(step_bound(step) == (t*t+1 if j == 0 else 1), "rotation norm")
        a = product(a, transpose(step))
    n = t*t+1
    check(moments(a) == (2*n, 2*n*n), "rotation Gram")
    shell = split_shell(x, q)
    check(q**8 <= x**3 and min(shell) > q, "rotation scale, epsilon 1/8")
    check(ranks(a, q) == (2, 2), "no base rebate")
    rr = {p: ranks(a, p) for p in shell}
    drops = {p: v for p, v in rr.items() if min(v) < 2}
    check(len(drops) == 2 and all(v == (1, 1) for v in drops.values()),
          "two drops in both reductions")
    p1, p2 = drops
    check(n == p1*p2, "proves shell credit equals cost exactly")
    target = sum((log_int(p)*F(q*(p-1), p*p) for p in shell), ZERO)
    cap, cost = log_int(q)*F(q, 2), log_int(n)*F(1, 2)
    check((target-cap).lo > F(q, 200), "rotation calibration")
    # Choose errors by equality, using D=C. No floating-point decision.
    ds, dc = target-cost, cost-cap
    check(ds.hi < 0 and dc.lo > 0 and (ds+dc).hi < F(32, 1000), "signed loss")
    print(f"\nSharp rotation  X={x}, q=k={q}, r=2, squared row norm={n}")
    print(f"  shell size={len(shell)}, drops={drops}, credit=cost={cost}")
    print(f"  signed errors ({ds}, {dc}), exact optimum T-cap={target-cap}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--expand", action="store_true",
                        help="also build and check the full 228-row direct sum")
    args = parser.parse_args()
    q, x = 5, 5
    audit("A / differences", differences(q, x), x, q, False)
    audit("B / cyclic shear", shear(q, x), x, q, False)
    _, rr, traces = audit("Two-step toy", two_steps(q, x), x, q, True)
    check(traces == (300, 4580) and rr == {5:(20,20), 13:(15,15), 17:(15,15)},
          "toy reference values")
    # eps=1/30, 32^(1/2-eps)=2^(7/3).
    check(5**3 <= 2**7, "five-step scale")
    data = cm_chain((2, -1), 1)
    a, rr, _ = audit("Five-step full shell", data, 32, q, True)
    check(a == [[(10, -49)]], "CM evaluation")
    check({p for p, pair in rr.items() if min(pair) == 0} == {41, 61},
          "full shell support")
    audit("Five-step shifted shell", data, 64, q, False)
    # This is a positive-margin window in the uploaded Lean definition.
    # eps=1/8, k=5, so 5^8 <= X^3 is precisely the scale condition.
    x = 226
    check(5**8 <= x**3, "calibrated scale")
    data, copies = five_step_swap((2, -1), x)
    a, rr, tr = audit("Five-step calibrated shell", data, x, q, True,
                      copies=copies, deficit=F(551, 1000), margin=F(1, 200))
    check(a[0][:2] == [(14, -27), (12, 6)], "swap polynomial")
    check(len(rr) == 72 and tr == (251940, 278426532), "calibrated moments")
    check({p: v for p, v in rr.items() if min(v) < 228} ==
          {1093: (171,171), 1117: (171,171)}, "calibrated rank drops")
    if args.expand:
        seed, gs, r = data
        full = (block(*([seed]*copies)), [block(*([g]*copies)) for g in gs], r*copies)
        af, rf, tf = audit("Expanded cross-check", full, x, q, True,
                           deficit=F(551, 1000), margin=F(1, 200))
        check(af == block(*([a]*copies)) and rf == rr and tf == tr,
              "explicit expansion disagrees with the direct-sum computation")
    check(split_shell(226, q) == split_shell(228, q), "same rational primes")
    sharp_rotation(228, q)
    print("\nAll exact checks gave the expected outcomes.")


if __name__ == "__main__":
    main()
