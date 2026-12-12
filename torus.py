#!/usr/bin/env python3
"""Sharp majority partitions of C_m □ C_n. Python 3.10+, standard library only.

Rows and columns, and the colours in the matrix, are numbered from zero.
This constructs and checks witnesses. For the upper bound see the paper;
OddTori.lean also formalizes the odd-by-odd case with both lengths >= 5.
The optional 'local' version requires every class to miss a row AND a column;
it is implemented for odd m,n >= 5 only.
"""
import argparse
import csv
from collections import Counter
from pathlib import Path


def optimum(m, n, local=False):
    """The number proved in the paper, not an exhaustive search."""
    if min(m, n) < 3:
        raise ValueError("a simple cycle needs at least three vertices")
    if local and (min(m, n) < 5 or m % 2 == 0 or n % 2 == 0):
        raise ValueError("--local requires odd m,n >= 5")
    if min(m, n) == 3:
        return max(m, n)
    base = (m // 2) * (n // 2)
    if m % 2 and n % 2:
        gain = (min(m, n) - 3) // 12
        return base + (gain if local else max(1, gain))
    return base + int(bool(m % 2 or n % 2))


def _groups(length, count):
    """Cyclic intervals in order; put all excess length in interval zero."""
    extra = length - 3 * count
    return [(0, 3 + extra)] + [(3 * i + extra, 3) for i in range(1, count)]


def _parts(start, length):
    """Partition an interval into pairs, with an initial triple if odd."""
    if length % 2:
        yield start, 3
        start, length = start + 3, length - 3
    for s in range(start, start + length, 2):
        yield s, 2


def construct(m, n, local=False):
    """Construct an optimal labelling in O(m*n) time and space."""
    expected = optimum(m, n, local)
    matrix = [[-1] * n for _ in range(m)]
    label = 0

    def rectangle(top, left, height, width):
        nonlocal label
        for i in range(top, top + height):
            row = matrix[i % m]
            for j in range(left, left + width):
                pos = j % n
                if row[pos] != -1:
                    raise ArithmeticError(("overlap", i % m, pos))
                row[pos] = label
        label += 1

    def subdivide(top, left, height, width):
        for i, h in _parts(top, height):
            for j, w in _parts(left, width):
                rectangle(i, j, h, w)

    if m == 3:
        for j in range(n):
            rectangle(0, j, m, 1)
    elif n == 3:
        for i in range(m):
            rectangle(i, 0, 1, n)
    elif m % 2 == 0 or n % 2 == 0:
        if m % 2:
            rectangle(0, 0, 1, n)
        if n % 2:
            rectangle(0, 0, m, 1)
        subdivide(m % 2, n % 2, m - m % 2, n - n % 2)
    else:
        q = (min(m, n) - 3) // 12
        if not local and q == 0:
            # The first row and first column are a single colour.
            matrix[0] = [0] * n
            for row in matrix:
                row[0] = 0
            label = 1
            subdivide(1, 1, m - 1, n - 1)
        else:
            k = 4 * q + 1
            rows = _groups(m, k)
            cols = _groups(n, k)
            for i, (top, h) in enumerate(rows):
                left, w = cols[(2 * i) % k]
                subdivide(top, left, h, w)
                for t in range(q):
                    j = (2 * i + 4 * t + 3) % k
                    left, w = cols[j]
                    subdivide(top, left, h + rows[(i + 1) % k][1],
                              w + cols[(j + 1) % k][1])
    if label != expected or any(-1 in row for row in matrix):
        raise ArithmeticError("incomplete construction or wrong label count")
    return matrix


def verify(matrix, local=False):
    """Inspect only the supplied labels, not the generation history.

    Returns: number of colours, histogram of class sizes, histogram of
    degrees inside classes. A feasible colouring need not be optimal.
    """
    m = len(matrix)
    n = len(matrix[0]) if m else 0
    if min(m, n) < 3 or any(len(row) != n for row in matrix):
        raise ValueError("expected a rectangular matrix with m,n >= 3")
    size, degree = Counter(), Counter()
    used_rows, used_cols = {}, {}
    for i, row in enumerate(matrix):
        above, below = matrix[i - 1], matrix[(i + 1) % m]
        for j, a in enumerate(row):
            if type(a) is not int or a < 0:
                raise ValueError(f"invalid label at {(i, j)}")
            d = ((a == above[j]) + (a == below[j]) +
                 (a == row[j - 1]) + (a == row[(j + 1) % n]))
            if d < 2:
                raise ValueError(f"at {(i, j)}, label {a} has only {d} same-label neighbours")
            size[a] += 1
            degree[d] += 1
            if local:
                used_rows[a] = used_rows.get(a, 0) | (1 << i)
                used_cols[a] = used_cols.get(a, 0) | (1 << j)
    if local and (any(v.bit_count() == m for v in used_rows.values()) or
                  any(v.bit_count() == n for v in used_cols.values())):
        raise ValueError("the extra nonspanning constraint fails")
    return len(size), dict(sorted(Counter(size.values()).items())), dict(sorted(degree.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, nargs="?")
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--local", action="store_true", help="nonspanning variant (odd m,n >= 5)")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--out", type=Path, help="write a new CSV file")
    group.add_argument("--check", type=Path, help="read and verify a headerless label CSV")
    args = parser.parse_args()
    if args.check is not None:
        if args.m is not None or args.n is not None:
            parser.error("--check gets dimensions from the CSV; omit m,n")
        with args.check.open("r", encoding="utf-8-sig", newline="") as f:
            matrix = [list(map(int, r)) for r in csv.reader(f)]
    elif args.m is None or args.n is None:
        parser.error("supply m n for construction, or --check FILE")
    else:
        matrix = construct(args.m, args.n, args.local)
    colours, sizes, degrees = verify(matrix, args.local)
    m, n = len(matrix), len(matrix[0])
    target = optimum(m, n, args.local)
    print(f"{m} x {n}: {m*n} vertices; {colours} colours; theorem: {target}")
    print("class size -> number of classes:", sizes)
    print("same-colour degree -> number of vertices:", degrees)
    if colours != target:
        raise SystemExit("feasible, but colour count differs from the theorem")
    print("PASS: feasible and attains the stated formula")
    if args.out:
        with args.out.open("x", encoding="utf-8", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(matrix)


if __name__ == "__main__":
    main()
