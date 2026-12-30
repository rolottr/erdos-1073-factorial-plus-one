#!/usr/bin/env python3
"""Gate-0 arithmetic checks for Erdős #1073.

Verifies with exact integer and Fraction arithmetic (standard library only):
1. Reverse-Wilson identity through 300, reflection and fibre checks through 2000.
2. Exact composite factorial-plus-one divisor counts A(x), A_semi(x) up to x = 20000
   and exact row prime-factor anatomy omega_{<= n^2}(n! + 1) for 1 <= n <= 60.
3. active-prime reduction E(Y) <= 2 B_box(Y) <= 2 A(Y^2 + 1),
   elementary telescoping tail sum <= 1/2, and a Dirichlet bound restricted to products below 20000.
4. clipped incidence criterion
      sum_{p <= Y} min(L, c_S(p)) <= |S| + L * B_sqfree_S(Y^2) <= |S| + L * A(Y^2)
   across full, Wilson-only, and non-Wilson-only row sets.
5. log(8/5) exact rational bracket, Holder interpolation grid maximum at t = 1 (5/13),
   and exact integer Sylvester resultant non-vanishing & size bounds for 1 <= h, k <= 4.
6. doubly-forced WxT quadratic family exact prime & modular-factorial witnesses.

Exit codes:
  0  - all checks pass (or --self-test positive control passed)
  10 - verification violation detected (used by direction-aware --self-test)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

VIOLATION_EXIT_CODE = 10


class ViolationError(Exception):
    """Raised on any failed mathematical verification check."""


def fail(code: str, detail: str) -> None:
    raise ViolationError(f"VIOLATION: [{code}] {detail}")


def sieve_primes(limit: int) -> List[int]:
    if limit < 2:
        return []
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0] = 0
    is_prime[1] = 0
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if is_prime[i]:
            start = i * i
            is_prime[start : limit + 1 : i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(2, limit + 1) if is_prime[i]]


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    r = math.isqrt(n)
    d = 5
    while d <= r:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def compute_Nq_exact(q: int) -> List[int]:
    """Return sorted list of n in [1, q - 1] with n! == -1 (mod q)."""
    res: List[int] = []
    cur = 1
    target = q - 1
    for n in range(1, q):
        cur = (cur * n) % q
        if cur == target:
            res.append(n)
    return res


def exact_val_fac_plus_1(n: int, q: int, x_max: int) -> int:
    """Exact valuation v_q(n! + 1) capped at q^v < x_max (assumes q | n! + 1)."""
    v = 1
    mod = q * q
    while mod < x_max:
        cur = 1
        for i in range(2, n + 1):
            cur = (cur * i) % mod
        if cur == mod - 1:
            v += 1
            if mod * q >= x_max:
                break
            mod *= q
        else:
            break
    return v


def verify_reverse_wilson_and_reflection(
    q_limit: int = 2000,
    stewart_coeff: int = 3,
    stewart_add: int = 2,
) -> Dict[str, object]:
    """Check reverse-Wilson identity, reflection symmetry, and Stewart bound for q <= q_limit."""
    primes = sieve_primes(q_limit)
    sum_g = 0
    max_g = 0
    max_g_q = 0
    non_pillai = 0
    for q in primes:
        nq = compute_Nq_exact(q)
        g = len(nq)
        sum_g += g
        if g == 1:
            non_pillai += 1
        if g > max_g:
            max_g = g
            max_g_q = q
        nq_set = set(nq)
        # Wilson element q - 1 must always be present
        if (q - 1) not in nq_set:
            fail("WILSON_MISSING", f"q={q} missing n=q-1 in N_q")
        # Odd reflection symmetry for odd primes
        if q > 2:
            for n in nq:
                if n % 2 == 1 and (q - 1 - n) not in nq_set:
                    fail("REFLECTION_ODD", f"q={q}, odd n={n} reflected to {q - 1 - n} not in N_q")
        # Reverse-Wilson identity: q | n!+1 <=> q | ((r-1)! + (-1)^r) where r = q - n
        if q <= 300:
            fac_mod = [1] * q
            for k in range(1, q):
                fac_mod[k] = (fac_mod[k - 1] * k) % q
            for n in range(1, q):
                r = q - n
                lhs = (fac_mod[n] + 1) % q == 0
                sign = 1 if (r % 2 == 0) else -1
                rhs = (fac_mod[r - 1] + sign) % q == 0
                if lhs != rhs:
                    fail("REVERSE_WILSON", f"q={q}, n={n}, r={r}: lhs={lhs} rhs={rhs}")
        # Exact integer Stewart bound: g <= stewart_coeff * q^(2/3) + stewart_add
        excess = g - stewart_add
        if excess > 0:
            if excess * excess * excess > (stewart_coeff ** 3) * q * q:
                fail(
                    "STEWART_BOUND",
                    f"q={q}: g={g} violates {stewart_coeff}*q^(2/3)+{stewart_add}",
                )
        # Exact integer GLS check for q >= 100: g^4 <= q^3
        if q >= 100 and (g ** 4) > (q ** 3):
            fail("GLS_EXPONENT", f"q={q}: g={g} violates g <= q^(3/4)")

    mean_g = Fraction(sum_g, len(primes))
    non_pillai_frac = Fraction(non_pillai, len(primes))
    print(
        f"[1] Reverse-Wilson & N_q (q <= {q_limit}, {len(primes)} primes): "
        f"sum_g={sum_g}, mean={mean_g} ({float(mean_g):.5f}), max_g={max_g} (q={max_g_q}), "
        f"non_pillai={non_pillai}/{len(primes)} ({float(non_pillai_frac):.5f})"
    )
    return {
        "q_limit": q_limit,
        "primes_checked": len(primes),
        "sum_g_le_2000": sum_g,
        "max_g_le_2000": max_g,
        "max_g_q_le_2000": max_g_q,
        "non_pillai_le_2000": non_pillai,
        "mean_g_le_2000": f"{float(mean_g):.5f}",
    }


def build_exact_divisors_and_rows(
    x_max: int = 20000,
    q_prime_max: int = 4000,
) -> Tuple[Dict[int, List[int]], Dict[int, int], Dict[int, Tuple[int, int]], Set[int]]:
    """Compute exact row prime tables (q <= q_prime_max), A(x_max), and A_semi(x_max)."""
    primes = sieve_primes(q_prime_max)
    row_primes: Dict[int, List[int]] = {}
    for q in primes:
        for n in compute_Nq_exact(q):
            row_primes.setdefault(n, []).append(q)
    for n in row_primes:
        row_primes[n].sort()

    # The first four rows give primes. On later rows every prime factor exceeds n, hence is at least 5.
    if x_max // 5 > q_prime_max:
        fail("RANGE_COVERAGE", f"x_max//5={x_max // 5} exceeds q_prime_max={q_prime_max}")

    composites: Dict[int, int] = {}  # u -> smallest witness n
    semiprimes: Dict[int, Tuple[int, int]] = {}  # u -> (p, q) with p <= q
    squares: Set[int] = set()
    n_sqrt = math.isqrt(x_max) + 1

    for n in range(1, n_sqrt + 1):
        qs = row_primes.get(n)
        if not qs:
            continue
        fac: List[Tuple[int, int]] = []
        for q in qs:
            if q * (n + 1) >= x_max:
                break
            v = exact_val_fac_plus_1(n, q, x_max) if q * q < x_max else 1
            fac.append((q, v))

        # DFS all composite divisors u < x_max
        stack: List[Tuple[int, int, int, int, int]] = [(0, 1, 0, 0, 0)]
        while stack:
            idx, prod, om, pmin, qmax = stack.pop()
            if om >= 2:
                if prod not in composites or n < composites[prod]:
                    composites[prod] = n
                if om == 2:
                    semiprimes[prod] = (pmin, qmax)
                    if pmin == qmax:
                        squares.add(prod)
            for i in range(idx, len(fac)):
                q, v = fac[i]
                if prod * q >= x_max:
                    break
                cur = prod
                for e in range(1, v + 1):
                    cur *= q
                    if cur >= x_max:
                        break
                    stack.append((i + 1, cur, om + e, q if om == 0 else pmin, q))

    return row_primes, composites, semiprimes, squares


def verify_exact_counts_and_rows(
    row_primes: Dict[int, List[int]],
    composites: Dict[int, int],
    semiprimes: Dict[int, Tuple[int, int]],
    squares: Set[int],
    n_row_max: int = 60,
    expected_a_10000: int = 28,
) -> Dict[str, object]:
    """Verify exact A(10000), A(20000), and row omega_{<= n^2}(n!+1) anatomy for n <= 60."""
    a_10000 = sum(1 for u in composites if u < 10000)
    a_semi_10000 = sum(1 for u in semiprimes if u < 10000)
    sq_10000 = sorted(u for u in squares if u < 10000)
    a_20000 = len(composites)
    a_semi_20000 = len(semiprimes)

    if a_10000 != expected_a_10000:
        fail("A_10000_MISMATCH", f"computed A(10000)={a_10000}, expected {expected_a_10000}")

    direct = {}
    for u in range(4, 20000):
        p = next((d for d in range(2, math.isqrt(u) + 1) if u % d == 0), None)
        if p is None:
            continue
        residue = 1
        for n in range(1, p):
            residue = residue * n % u
            if residue == u - 1:
                direct[u] = n
                break
    if direct != composites:
        fail("DIRECT_SCAN", "divisors or least witnesses differ from direct scan")
    for u, n in composites.items():
        if u < 4 or is_prime_trial(u):
            fail("NOT_COMPOSITE", f"u={u} is not composite")
        cur = 1
        for k in range(2, n + 1):
            cur = (cur * k) % u
        if (cur + 1) % u != 0:
            fail("DIVISIBILITY_FAIL", f"u={u} does not divide {n}! + 1")

    # Exact row omega_{<= n^2}(n!+1) for 1 <= n <= n_row_max (requires primes up to n_row_max^2 = 3600)
    w_rows = 0
    nw_rows = 0
    w_ge2 = 0
    nw_ge2 = 0
    w_max = 0
    nw_max = 0
    om_18 = 0
    for n in range(1, n_row_max + 1):
        qs = [q for q in row_primes.get(n, []) if q <= n * n]
        k = len(qs)
        if n == 18:
            om_18 = k
        if is_prime_trial(n + 1):
            w_rows += 1
            if k >= 2:
                w_ge2 += 1
            if k > w_max:
                w_max = k
        else:
            nw_rows += 1
            if k >= 2:
                nw_ge2 += 1
            if k > nw_max:
                nw_max = k

    if om_18 != 5:
        fail("ROW_18_MISMATCH", f"omega_{{<=324}}(18!+1)={om_18}, expected 5 (19,23,29,61,67)")

    print(
        f"[2] Exact A(x) & rows (n <= {n_row_max}): A(10000)={a_10000} (semi={a_semi_10000}, sq={sq_10000}), "
        f"A(20000)={a_20000} (semi={a_semi_20000}); "
        f"Wilson(n<=60): max={w_max}, ge2={w_ge2}/{w_rows}; "
        f"Non-Wilson: max={nw_max}, ge2={nw_ge2}/{nw_rows}"
    )
    return {
        "a_10000": a_10000,
        "a_semi_10000": a_semi_10000,
        "squares_lt_10000": len(sq_10000),
        "a_20000": a_20000,
        "a_semi_20000": a_semi_20000,
        "row_18_omega_le_n2": om_18,
        "wilson_max_le_60": w_max,
        "nonwilson_max_le_60": nw_max,
    }


def verify_active_primes(
    composites: Dict[int, int],
    semiprimes: Dict[int, Tuple[int, int]],
    e_factor_num: int = 2,
    e_factor_den: int = 1,
    tail_cap: Fraction = Fraction(1, 2),
) -> Dict[str, object]:
    """Verify E(Y) <= 2 B_box(Y) <= 2 A(Y^2+1), tail sum <= 1/2,
    and the peeling bound for the restricted list of products."""
    y_grid = [20, 50, 100, 140]
    e_vals: Dict[int, int] = {}
    for Y in y_grid:
        active: Set[int] = set()
        b_box = 0
        for u, (p, q) in semiprimes.items():
            if q <= Y:
                b_box += 1
                active.add(p)
                active.add(q)
        e_y = len(active)
        a_y2 = sum(1 for u in composites if u < Y * Y + 1)
        if e_y * e_factor_den > e_factor_num * b_box:
            fail(
                "ACTIVE_PRIME_BOX",
                f"Y={Y}: E(Y)={e_y} > ({e_factor_num}/{e_factor_den})*B_box={Fraction(e_factor_num * b_box, e_factor_den)}",
            )
        if b_box > a_y2:
            fail("PAIR_COUNT", f"Y={Y}: {b_box} pairs exceed {a_y2} hits")
        if e_y * e_factor_den > e_factor_num * a_y2:
            fail(
                "ACTIVE_PRIME_A",
                f"Y={Y}: E(Y)={e_y} > ({e_factor_num}/{e_factor_den})*A(Y^2+1)={Fraction(e_factor_num * a_y2, e_factor_den)}",
            )
        e_vals[Y] = e_y

    # Exact elementary telescoping bound: sum_{k=1}^K 1/(4 k^2) <= 1/2 for K = 1..500
    running = Fraction(0)
    for k in range(1, 501):
        running += Fraction(1, 4 * k * k)
        if running > tail_cap:
            fail("TAIL_SUM_BOUND", f"K={k}: sum 1/(4 k^2) = {running} ({float(running):.6f}) > {tail_cap}")

    # Verify the peeling bound on the enumerated composites (X = 20000) at s = 2, 3.
    # Only larger endpoints q are guaranteed to be active by cutoff q.
    # A smaller prime remainder p can first appear at partner cutoff q >> p (e.g., p=7 in 6!+1 = 7*103
    # satisfies 7 in active(103) \ active(7)). Thus the prime-remainder sum uses E(X), which bounds the endpoint count for products below X.
    larger_active = sorted({q for (_, q) in semiprimes.values()})
    all_active = sorted({p for (p, q) in semiprimes.values()} | {q for (p, q) in semiprimes.values()})
    # Concrete witness that smaller active prime need not lie in E(p): p = 7 in active(103) \ active(7)
    e7_set = {p for (p, q) in semiprimes.values() if q <= 7} | {q for (p, q) in semiprimes.values() if q <= 7}
    e103_set = {p for (p, q) in semiprimes.values() if q <= 103} | {q for (p, q) in semiprimes.values() if q <= 103}
    if 7 in e7_set or 7 not in e103_set:
        fail("ACTIVE_ENDPOINT_WITNESS", f"expected 7 in active(103) \\ active(7), got 7 in active(7)={7 in e7_set}, 7 in active(103)={7 in e103_set}")

    tail_by_s: Dict[int, Fraction] = {}
    for s_exp in (2, 3):
        t_sel = None
        tail_s = Fraction(0)
        for t in range(1, 8):
            ts = sum((Fraction(1, q ** s_exp) for q in larger_active if q > t), Fraction(0))
            if ts <= tail_cap:
                t_sel = t
                tail_s = ts
                break
        if t_sel is None:
            fail("NO_VALID_T", f"s={s_exp}: could not find t <= 7 with larger-endpoint tail <= {tail_cap}")
        tail_by_s[s_exp] = tail_s

        # Verify the exact recursion bound: A_s(X) <= 2(t! + 2) + the number of endpoints of semiprimes below X
        a_s_x = sum((Fraction(1, u ** s_exp) for u in composites), Fraction(0))
        a_x = len(composites)
        endpoints = len(all_active)
        weight_bound = Fraction(2 * (math.factorial(t_sel) + 2) + endpoints)
        if a_s_x > weight_bound:
            fail("DIRICHLET_AS", f"s={s_exp}, t={t_sel}: A_s={a_s_x} > {weight_bound}")
        count_bound = (20000 ** s_exp) * (2 * (math.factorial(t_sel) + 2) + endpoints)
        if a_x > count_bound:
            fail("DIRICHLET", f"s={s_exp}, t={t_sel}: A(X)={a_x} > {count_bound}")

    print(
        f"[3] E(Y) & Dirichlet tail: E(100)={e_vals[100]}, E(140)={e_vals[140]}; "
        f"sum_{{k<=500}} 1/(4k^2)={float(running):.6f} <= {float(tail_cap):.4f}; "
        f"larger-endpoint tail(s=2)={float(tail_by_s[2]):.6f}, tail(s=3)={float(tail_by_s[3]):.6f}; "
        f"7 in active(103)\\active(7) witness & restricted-product count verified"
    )
    return {
        "e_100": e_vals[100],
        "e_140": e_vals[140],
        "tail_sum_500_float": f"{float(running):.6f}",
        "active_tail_s2_float": f"{float(tail_by_s[2]):.6f}",
    }


def verify_clipped_incidence(
    row_primes: Dict[int, List[int]],
    semiprime_scale_num: int = 1,
    semiprime_scale_den: int = 1,
) -> Dict[str, object]:
    """Verify (tightened):
       sum_{p <= Y} min(L, c_S(p)) <= |S| + (scale) * L * B_sqfree_S(Y^2)
    across full, Wilson-only, and non-Wilson-only sets S for N in {20, 40, 60}."""
    checked_cases = 0
    max_ratio_l1 = Fraction(0)
    best_label = ""
    for N in (20, 40, 60):
        s_all = list(range(1, N + 1))
        s_wilson = [n for n in s_all if is_prime_trial(n + 1)]
        s_nonwilson = [n for n in s_all if not is_prime_trial(n + 1)]
        for name, s_set in (("ALL", s_all), ("WILSON", s_wilson), ("NONWILSON", s_nonwilson)):
            for Y in (N, N * N):
                c_p: Dict[int, int] = {}
                b_sqf: Set[int] = set()
                for n in s_set:
                    qs = [q for q in row_primes.get(n, []) if q <= Y]
                    for q in qs:
                        c_p[q] = c_p.get(q, 0) + 1
                    for i in range(len(qs)):
                        for j in range(i + 1, len(qs)):
                            prod = qs[i] * qs[j]
                            if prod >= Y * Y:
                                fail("STRICT_Y2_BOUND", f"p*q={prod} >= Y^2={Y * Y}")
                            b_sqf.add(prod)
                b_cnt = len(b_sqf)
                for L in (1, 2, 3, 5, 100):
                    lhs = sum(min(L, c) for c in c_p.values())
                    # Exact rational check: lhs <= |S| + (num/den) * L * b_cnt
                    if lhs * semiprime_scale_den > len(s_set) * semiprime_scale_den + semiprime_scale_num * L * b_cnt:
                        fail(
                            "CLIPPED_INCIDENCE",
                            f"{name}[1..{N}] Y={Y} L={L}: lhs={lhs} > |S|={len(s_set)} + "
                            f"{semiprime_scale_num}/{semiprime_scale_den}*{L}*{b_cnt}",
                        )
                    checked_cases += 1
                    if L == 1 and Y == N * N and len(s_set) > 0:
                        r = Fraction(lhs, len(s_set))
                        if r > max_ratio_l1:
                            max_ratio_l1 = r
                            best_label = f"{name}[1..{N}]"

    print(
        f"[4] Clipped Incidence: {checked_cases} cases PASSED (strict < Y^2, B_sqfree); "
        f"max L=1 ratio LHS/|S|={max_ratio_l1} ({float(max_ratio_l1):.4f}) on {best_label}"
    )
    return {
        "clipped_cases_checked": checked_cases,
        "clipped_max_l1_ratio": f"{float(max_ratio_l1):.4f}",
    }


def poly_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def build_Fh(h: int, shift: int = 0) -> List[int]:
    """Return coefficients [c_0, ..., c_h] of prod_{i=1}^h (X + shift + i) - 1."""
    poly = [1]
    for i in range(1, h + 1):
        poly = poly_mul(poly, [shift + i, 1])
    poly[0] -= 1
    return poly


def exact_int_det(mat: List[List[int]]) -> int:
    """Bareiss exact fraction-free integer determinant."""
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap = None
            for i in range(k + 1, n):
                if a[i][k] != 0:
                    swap = i
                    break
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        piv = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * piv - a[i][k] * a[k][j]) // prev_piv
            a[i][k] = 0
        prev_piv = piv
    return sign * a[n - 1][n - 1]


def sylvester_resultant(f: Sequence[int], g: Sequence[int]) -> int:
    """Exact integer resultant Res(f, g) for polynomials [c_0, ..., c_d] (descending in matrix)."""
    m = len(f) - 1
    n = len(g) - 1
    f_desc = list(reversed(f))
    g_desc = list(reversed(g))
    size = m + n
    mat = [[0] * size for _ in range(size)]
    for i in range(n):
        for j, c in enumerate(f_desc):
            mat[i][i + j] = c
    for i in range(m):
        for j, c in enumerate(g_desc):
            mat[n + i][i + j] = c
    return exact_int_det(mat)


def verify_log85_barrier(
    holder_max_cap: Fraction = Fraction(5, 13),
    log85_lo_target: Fraction = Fraction(470003, 1000000),
    log85_hi_target: Fraction = Fraction(470004, 1000000),
) -> Dict[str, object]:
    """Verify exact log(8/5) rational bracket, Holder grid maximum at t=1 (5/13),
    and exact Sylvester resultants R_{h,k} != 0 for 1 <= h, k <= 4."""
    # Exact alternating series for log(8/5) = log(1 + 3/5) = sum_{k>=1} (-1)^(k-1) (3/5)^k / k
    x = Fraction(3, 5)
    s_odd = Fraction(0)
    s_even = Fraction(0)
    partial = Fraction(0)
    for k in range(1, 25):
        term = (x ** k) / k
        if k % 2 == 1:
            partial += term
            s_odd = partial
        else:
            partial -= term
            s_even = partial
    # Alternating decreasing terms => s_even < log(8/5) < s_odd
    if not (log85_lo_target < s_even and s_odd < log85_hi_target):
        fail(
            "LOG85_BRACKET",
            f"log(8/5) bracket [{float(s_even):.9f}, {float(s_odd):.9f}] "
            f"not inside ({float(log85_lo_target):.6f}, {float(log85_hi_target):.6f})",
        )

    # Holder interpolation threshold alpha(t) = (2 + 8t) / (7 + 19t) on t in [1/3, 1]
    grid_t = [Fraction(1, 3) + Fraction(2 * i, 3 * 30) for i in range(31)]
    prev_val = None
    for t in grid_t:
        val = (2 + 8 * t) / (7 + 19 * t)
        if prev_val is not None and val <= prev_val:
            fail("HOLDER_MONOTONE", f"alpha({t})={val} <= prev={prev_val}")
        if val > holder_max_cap:
            fail("HOLDER_MAX_CAP", f"alpha({t})={val} ({float(val):.6f}) > cap {holder_max_cap} ({float(holder_max_cap):.6f})")
        prev_val = val
    if prev_val != Fraction(5, 13):
        fail("HOLDER_ENDPOINT", f"alpha(1)={prev_val} != 5/13")

    # Exact integer Sylvester resultants R_{h,k} = Res(F_h(X), F_k(X+h)) for 1 <= h, k <= 4
    max_abs_res = 0
    res_pairs = 0
    for h in range(1, 5):
        fh = build_Fh(h, 0)
        for k in range(1, 5):
            gk = build_Fh(k, h)
            r_hk = sylvester_resultant(fh, gk)
            if r_hk == 0:
                fail("RESULTANT_ZERO", f"R_{{{h},{k}}} = 0")
            # Exact root-modulus bound: |R_{h,k}| <= ((2h + k + 2)^k + 1)^h
            bound = ((2 * h + k + 2) ** k + 1) ** h
            if abs(r_hk) > bound:
                fail("RESULTANT_SIZE", f"|R_{{{h},{k}}}|={abs(r_hk)} > bound={bound}")
            if abs(r_hk) > max_abs_res:
                max_abs_res = abs(r_hk)
            res_pairs += 1

    print(
        f"[5] log(8/5) & resultants: log(8/5) in [{float(s_even):.9f}, {float(s_odd):.9f}], "
        f"Holder max={prev_val} ({float(prev_val):.6f}), "
        f"{res_pairs} resultants R_{{h,k}} != 0 (max |R_4,4|={max_abs_res})"
    )
    return {
        "log85_lo_9dp": f"{float(s_even):.9f}",
        "log85_hi_9dp": f"{float(s_odd):.9f}",
        "holder_max_alpha": "5/13",
        "resultants_checked": res_pairs,
        "resultant_4_4_abs": max_abs_res,
    }


def verify_wxt_witnesses(
    s_list: Sequence[int] = (23, 115, 193),
) -> Dict[str, object]:
    """Verify exact doubly-forced WxT composite witnesses p=(9s^2+1)/2, q=(27s^2+1)/4."""
    verified = 0
    first_prod = 0
    for s in s_list:
        if s % 2 == 0:
            fail("WXT_PARITY", f"s={s} is even")
        p = (9 * s * s + 1) // 2
        q = (27 * s * s + 1) // 4
        if not is_prime_trial(p) or not is_prime_trial(q):
            fail("WXT_NOT_PRIME", f"s={s}: p={p} or q={q} is not prime")
        # Check ((q - 1)/3)! == 1 (mod q) AND (p - 1)! == -1 (mod q)
        m = (q - 1) // 3
        cur = 1
        val_m = 0
        for k in range(2, p):
            cur = (cur * k) % q
            if k == m:
                val_m = cur
        if val_m != 1:
            fail("WXT_CR_FAIL", f"s={s}, q={q}: ((q-1)/3)! mod q = {val_m} != 1")
        if cur != q - 1:
            fail("WXT_DIV_FAIL", f"s={s}, p={p}, q={q}: (p-1)! mod q = {cur} != q-1")
        if first_prod == 0:
            first_prod = p * q
        verified += 1

    print(
        f"[6] WxT quadratic witnesses ({verified} checked: s={list(s_list)}): "
        f"all prime, CR=1, and pq | (p-1)!+1; smallest pq={first_prod}"
    )
    return {
        "wxt_witnesses_verified": verified,
        "wxt_smallest_pq": first_prod,
    }


def run_all_checks(write_constants_path: Path | None = None) -> Dict[str, object]:
    c1 = verify_reverse_wilson_and_reflection()
    row_primes, composites, semiprimes, squares = build_exact_divisors_and_rows()
    c2 = verify_exact_counts_and_rows(row_primes, composites, semiprimes, squares)
    c3 = verify_active_primes(composites, semiprimes)
    c4 = verify_clipped_incidence(row_primes)
    c5 = verify_log85_barrier()
    c6 = verify_wxt_witnesses()

    constants: Dict[str, object] = {}
    for d in (c1, c2, c3, c4, c5, c6):
        constants.update(d)

    if write_constants_path is not None:
        script_path = Path(__file__).resolve()
        sha = hashlib.sha256(script_path.read_bytes()).hexdigest()
        payload = {
            "script": script_path.name,
            "script_sha256": sha,
        }
        payload.update(constants)
        write_constants_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")

    print("ALL_CHECKS_PASSED")
    return constants


def run_self_test() -> int:
    """Direction-aware planted-failure and positive-control suite calling real verifiers."""
    row_primes, composites, semiprimes, squares = build_exact_divisors_and_rows()

    planted_faults = [
        (
            "stewart_tightened_down",
            lambda: verify_reverse_wilson_and_reflection(q_limit=200, stewart_coeff=0, stewart_add=2),
        ),
        (
            "active_prime_cap_tightened",
            lambda: verify_active_primes(composites, semiprimes, e_factor_num=1, e_factor_den=2),
        ),
        (
            "clipped_incidence_cap_tightened",
            lambda: verify_clipped_incidence(row_primes, semiprime_scale_num=0, semiprime_scale_den=1),
        ),
        (
            "holder_cap_tightened",
            lambda: verify_log85_barrier(holder_max_cap=Fraction(5, 13) - Fraction(1, 1000)),
        ),
        (
            "wxt_false_witness_s25",
            lambda: verify_wxt_witnesses(s_list=(25,)),
        ),
    ]

    expected = ["STEWART_BOUND", "ACTIVE_PRIME_BOX", "CLIPPED_INCIDENCE", "HOLDER_MAX_CAP", "WXT_NOT_PRIME"]
    caught = 0
    for (name, fn), code in zip(planted_faults, expected, strict=True):
        try:
            fn()
        except ViolationError as exc:
            if not str(exc).startswith(f"VIOLATION: [{code}]"):
                raise
            print(f"SELF_TEST_CAUGHT {name}: {exc}")
            caught += 1
            continue
        print(f"SELF_TEST_MISSED {name}: planted violation unexpectedly passed!")
        return 1

    if caught != len(planted_faults):
        return 1

    # Positive control: restore original valid parameters on all real verifiers
    verify_reverse_wilson_and_reflection(q_limit=200)
    verify_exact_counts_and_rows(row_primes, composites, semiprimes, squares)
    verify_active_primes(composites, semiprimes)
    verify_clipped_incidence(row_primes)
    verify_log85_barrier()
    verify_wxt_witnesses(s_list=(23,))
    print("CONTROL_OK")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Gate-0 exact verifier for Erdos #1073")
    parser.add_argument("--self-test", action="store_true", help="Run direction-aware planted-fault & control suite")
    parser.add_argument("--plant-fault", choices=["stewart", "active", "clipped", "holder", "wxt"], help="Trigger one planted fault and exit with code 10")
    parser.add_argument("--write-constants", type=Path, help="Emit constants.json bound to script_sha256")
    args = parser.parse_args(argv)

    try:
        if args.plant_fault:
            row_primes, composites, semiprimes, _ = build_exact_divisors_and_rows()
            if args.plant_fault == "stewart":
                verify_reverse_wilson_and_reflection(q_limit=200, stewart_coeff=0, stewart_add=2)
            elif args.plant_fault == "active":
                verify_active_primes(composites, semiprimes, e_factor_num=1, e_factor_den=2)
            elif args.plant_fault == "clipped":
                verify_clipped_incidence(row_primes, semiprime_scale_num=0, semiprime_scale_den=1)
            elif args.plant_fault == "holder":
                verify_log85_barrier(holder_max_cap=Fraction(5, 13) - Fraction(1, 1000))
            elif args.plant_fault == "wxt":
                verify_wxt_witnesses(s_list=(25,))
            print("UNEXPECTED_PASS_ON_PLANTED_FAULT")
            return 1
        if args.self_test:
            return run_self_test()
        run_all_checks(write_constants_path=args.write_constants)
        return 0
    except ViolationError as exc:
        print(str(exc), file=sys.stderr)
        return VIOLATION_EXIT_CODE


if __name__ == "__main__":
    raise SystemExit(main())
