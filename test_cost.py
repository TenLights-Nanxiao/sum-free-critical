"""Exact finite computations for AGrowth.Blocks.value. No third-party packages.

Run python test_cost.py to compare the dynamic program with direct enumeration.
For a prescribed sequence use values([b_1, b_128, b_(128^2), ...]).
A length-H input gives the H+1 optimum costs, including zero at horizon zero.
Integers and fractions are exact. No finite run decides uniform boundedness.
"""

from fractions import Fraction as Q
from itertools import product
import argparse

BASE = 128


def values(samples, paths=False):
    """Forward dynamic program. State (i,j) uses j=0 when no earlier edge was marked."""
    b = [Q(x) for x in samples]
    H = len(b)
    if any(x <= 0 for x in b):
        raise ValueError("All samples must be positive.")
    g = [BASE**i for i in range(H + 1)]
    table = [{} for _ in g]
    table[0][0] = Q(0)
    parent = {}
    for i in range(H):
        for j, best in table[i].items():
            memory = 0 if j == 0 else g[j]**2
            for t in range(i + 1, H + 1):
                for k, owed in ((j, g[t]), (t, memory)):
                    new = best + g[t]*(g[i]+owed)/b[i]
                    if k not in table[t] or new < table[t][k]:
                        table[t][k] = new
                        if paths:
                            parent[t, k] = (i, j)
    result = [min(row.values()) for row in table]
    if not paths:
        return result
    t = H
    k = min(table[t], key=table[t].get)
    chosen = []
    while t:
        i, j = parent[t, k]
        chosen.append((i, t, k == t))
        t, k = i, j
    return result, list(reversed(chosen))


def evaluate(samples, path):
    """Re-evaluate a list of edges without using the dynamic-program table."""
    current = 0
    total = Q(0)
    last_mark = None
    for start, end, mark in path:
        if start != current or not start < end <= len(samples):
            raise ValueError("Invalid path")
        if mark:
            extra = 0 if last_mark is None else BASE**(2*last_mark)
            last_mark = end
        else:
            extra = BASE**end
        total += Q(BASE**end*(BASE**start+extra))/Q(samples[start])
        current = end
    if current != len(samples):
        raise ValueError("Path did not reach its horizon")
    return total


def exhaustive(samples):
    """Test all 2*3^(H-1) labeled partitions at a positive horizon H."""
    H = len(samples)
    if H == 0:
        return Q(0)
    best = None
    for choices in product((0, 1, 2), repeat=H-1):
        for final in (1, 2):
            start = 0
            path = []
            for end, mode in enumerate(choices+(final,), 1):
                if mode:
                    path.append((start, end, mode == 2))
                    start = end
            x = evaluate(samples, path)
            if best is None or x < best:
                best = x
    return best


def examples(H):
    return {
        "quadratic": [BASE**(2*i) for i in range(H)],
        "one log": [(1+i)*BASE**(2*i) for i in range(H)],
        "two powers of log": [(1+i)**2*BASE**(2*i) for i in range(H)],
        "long flat intervals": [BASE**(14*(i//6)) for i in range(H)],
        "alternating plateaus": [Q(3*BASE**(4*(i//2)),7) for i in range(H)],
    }


def test():
    count = paths = 0
    for samples in examples(8).values():
        for i in range(9):
            data = samples[:i]
            result, path = values(data, True)
            expected = exhaustive(data)
            if result[-1] != expected or evaluate(data, path) != expected:
                raise AssertionError((data, path, expected))
            if result != sorted(result):
                raise AssertionError("Costs must be nondecreasing in the horizon")
            count += 1
            paths += 1 if i == 0 else 2*3**(i-1)
    print(f"PASS. {count} exact checks, {paths} labeled paths examined.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=int, default=0, metavar="H",
                        help="Print sample results through horizon H (cubic time).")
    args = parser.parse_args()
    test()
    if args.table > 0:
        for name, samples in examples(args.table).items():
            totals, chosen = values(samples, True)
            print(name, "minimum =", totals[-1])
            print("  optimal path", chosen)

