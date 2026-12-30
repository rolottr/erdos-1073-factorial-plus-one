"""Small exact checks for the prime support and clipped incidence inequalities."""
import argparse
import hashlib
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


def require(condition, label):
    if not condition:
        print("VIOLATION: " + label, file=sys.stderr)
        raise SystemExit(10)


def primes(y):
    return [p for p in range(2, y + 1)
            if all(p % i for i in range(2, math.isqrt(p) + 1))]


def rows(y):
    ps = primes(y)
    bound = math.factorial(y) ** 2
    table, edges, support = [], set(), set()
    for n in range(y):
        f = math.factorial(n) + 1
        g = math.gcd(f, bound)
        factors = [p for p in ps if f % p == 0]
        squares = [p for p in factors if f % (p*p) == 0]
        table.append((factors, squares))
        if g > 1 and g not in ps:
            support.update(factors)
        for p, q in itertools.combinations_with_replacement(factors, 2):
            if f % (p*q) == 0:
                edges.add((p, q))
    require(support == {p for e in edges for p in e}, f"gcd support y={y}")
    require(len({p*q for p, q in edges}) == len(edges), f"pair recovery y={y}")
    require(len(support) <= 2 * len(edges), f"support bound y={y}")
    return table, edges, support


def clipped(table, selected, cap, edge_count):
    counts = {}
    occupied = 0
    for n in selected:
        factors, squares = table[n]
        occupied += bool(factors)
        for k, labels in enumerate((factors, squares)):
            for p in labels:
                counts[p, k] = counts.get((p, k), 0) + 1
    total = sum(min(cap, c) for c in counts.values())
    require(total <= occupied + cap * edge_count, "clipped surplus across occupied rows")
    return total - occupied


def check_tail(labels, power, t):
    tail = sorted(q for q in labels if q >= t)
    weight = Fraction(0)
    for k, q in enumerate(tail, 1):
        require(4*k*k <= q**power, "tail premise")
        weight += Fraction(1, q**power)
        require(2*weight + Fraction(1, k+1) <= 1, f"tail inequality k={k}")
    return weight


def wilson_test(y, table, edges):
    ps = primes(y)
    wilson = set()
    for p in ps:
        f = math.factorial(p-1)+1
        require(f % p == 0, "Wilson divisibility")
        for q in ps:
            if (f//p) % q == 0:
                require(q >= p and (p, q) in edges, "Wilson ordering and lift")
                wilson.add((p, q))
    for x in (4, 25, 26, 721, 722, y*y, y*y+1):
        counted = {(p,q) for p,q in wilson if p*q < x}
        products = {p*q for p,q in edges if p*q < x}
        require(len(counted) <= len(products), "Wilson strict cutoff")
    for factors, _ in table:
        pairs = set(itertools.combinations(factors, 2))
        k = len(factors)
        require(pairs <= edges and k*(k-1) == 2*len(pairs), "single-row pair count")


def mark_test(y, edges, support):
    ps = primes(y)
    rows_f = [math.factorial(n) + 1 for n in range(y)]

    def marked(side):
        m = math.prod(side)
        factors = set()
        for f in rows_f:
            g = math.gcd(m, f)
            if g > 1:
                factors.update(q for q in ps if (f//g) % q == 0)
        via_pairs = {q for p,q in edges | {(b,a) for a,b in edges}
                     if p in side and (q not in side or p == q)}
        require(factors == via_pairs, "gcd mask orientation or square")
        require(len(factors) <= len(edges), "charge one product per marked prime")
        return factors

    all_ps = set(ps)
    if y <= 31:
        for i in range(1 << len(ps)):
            marked({p for j, p in enumerate(ps) if (i >> j) & 1})
    side = set()
    for q in ps:
        if all((p, q) not in edges for p in side):
            side.add(q)
    require(marked(side) | marked(all_ps - side) == support, "complementary masks")
    covered = set()
    for j in range(y.bit_length()):
        zeros = {p for p in ps if ((p >> j) & 1) == 0}
        covered.update(marked(zeros))
        covered.update(marked(all_ps - zeros))
    require(covered == support, "predetermined bit partition")


def check_cutoff(y, table, edges):
    witnesses = {}
    for u in range(2, y*y+1):
        p = next((d for d in range(2, math.isqrt(u)+1) if u % d == 0), None)
        if p is None:
            continue
        residue = 1
        for n in range(p):
            if n:
                residue = residue * n % u
            if (residue + 1) % u == 0:
                witnesses.setdefault(u, []).append(n)
    require(set(p*q for p, q in edges) <= witnesses.keys(), "strict cutoff")
    for u, ns in witnesses.items():
        p = next(p for p in primes(y) if u % p == 0)
        v = u // p
        q = next(d for d in range(2, v+1) if v % d == 0)
        require(q >= p and u % (p*q) == 0, "peel")
        for n in ns:
            require(q > n and p in table[n][0], "witness bound")
            if v != q:
                require(u//q in witnesses and n in witnesses[u//q], "composite remainder")
    return witnesses


def control(planted):
    table, edges, _ = rows(5)
    require(edges == {(5, 5)}, "Wilson square calibration")
    clipped(table, [4], 1, len(edges) - int(planted))


def run():
    control(False)
    trials = 0
    for y in range(1, 13):
        table, edges, _ = rows(y)
        for mask in range(1 << y):
            selected = [i for i in range(y) if (mask >> i) & 1]
            for cap in range(y+1):
                clipped(table, selected, cap, len(edges))
                trials += 1
    records = []
    for y in [4, 5, 6, 11, 12, 13, 18, 19, 23, 24, 25, 31, 47, 64, 100, 128, 256, 512, 1024]:
        table, edges, support = rows(y)
        for cap in (0, 1, 2, 4, y, y+1):
            for selected in (range(y), range(0, y, 2), range(y//2, y), [p-1 for p in primes(y)]):
                clipped(table, selected, cap, len(edges))
        wilson_test(y, table, edges)
        mark_test(y, edges, support)
        if y <= 128:
            witnesses = check_cutoff(y, table, edges)
            if y == 100:
                require(sorted(witnesses)[:7] == [25, 121, 169, 437, 551, 667, 721], "OEIS prefix")
                require(sum(u < 25 for u in witnesses) == 0 and witnesses[25] == [4], "strict boundary")
        tail = check_tail({q for _, q in edges}, 2, 2)
        records.append([y, len(support), len(edges)])
        print(f"y={y} active={len(support)} pairs={len(edges)} tail={float(tail):.8f} "
              f"slack={float(Fraction(1, 2)-tail):.8f}")
    for m in (1, 2, 8, 64, 1024):
        check_tail(range(2, 2*m+1, 2), 2, 2)
    require(math.factorial(18) % (19*23*29) == 19*23*29-1 and 29**2 < 842 <= 19*23*29,
            "subset product obstruction")
    w = (math.factorial(10)+1)//11
    require(w > 11**4 and all(w % d for d in range(2,math.isqrt(w)+1)), "rough Wilson quotient")
    values = {"wilson": w, "trials": trials, "max_y": records[-1][0], "active": records[-1][1],
              "pairs": records[-1][2], "cutoff": 842}
    source = Path(__file__)
    manifest = {"script": source.name, "script_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                "constants": {k: str(v) for k, v in values.items()}}
    source.with_name("constants.json").write_text(json.dumps(manifest, indent=2, sort_keys=True)+"\n")
    print(json.dumps(values, sort_keys=True))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", choices=["planted", "control"], nargs="?", const="planted")
    args = parser.parse_args()
    if args.self_test:
        control(args.self_test == "planted")
        print("CONTROL_OK")
    else:
        run()


if __name__ == "__main__":
    main()
