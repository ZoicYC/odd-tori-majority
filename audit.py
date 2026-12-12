#!/usr/bin/env python3
"""Independent finite cross-checks, NOT the general upper-bound proof.
Run with Python 3.10 or later. No third-party modules are imported.
"""
import csv
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from torus import construct, optimum, verify


def require(condition, info):
    if not condition:
        raise AssertionError(info)


def look_up_27(x, y):
    """Pointwise formula in OddTori.lean (Torus27.colour). No rectangle stamping."""
    i = x // 3
    d = (y // 3 - 2 * i) % 9
    if d == 0:
        return 19 * i
    b = int(d % 4 in {1, 2})
    origin = (i - b) % 9
    band = int(d + 2 * b >= 7)
    u = (x % 3 + 3 * b) // 2
    v = (y % 3 + 3 * int(d % 2 == 0)) // 2
    return 19 * origin + 9 * band + 3 * u + v + 1


def check_csv():
    with Path(__file__).with_name("torus27.csv").open(encoding="utf-8-sig", newline="") as f:
        data = [list(map(int, row)) for row in csv.reader(f)]
    expected = [[look_up_27(i, j) for j in range(27)] for i in range(27)]
    require(data == expected == construct(27, 27), "mismatch between three descriptions")
    result = verify(data, local=True)
    require(result == (171, {4: 162, 9: 9}, {2: 684, 3: 36, 4: 9}), result)
    print("27 x 27 CSV, pointwise rule and block constructor agree:", result)
    data[0][0] = 999
    try:
        verify(data)
    except ValueError:
        print("Negative control: a singleton label at (0,0) was rejected.")
    else:
        raise AssertionError("corrupted certificate accepted")


def test_range(limit=81):
    for local, sizes in [(False, range(3, limit + 1)), (True, range(5, limit + 1, 2))]:
        checked = cells = 0
        for m in sizes:
            for n in sizes:
                k, _, hist = verify(construct(m, n, local), local)
                require(k == optimum(m, n, local) and sum(hist.values()) == m * n, (m, n))
                checked += 1
                cells += m * n
        print(f"Local={local}: {checked} ordered dimensions through {limit}; {cells} vertex checks.")


def planar(h=5, w=6):
    """All nonempty subsets of an h by w box with internal min-degree 2.

    A prefix is pruned only when some fully exposed vertex fails its degree
    condition. We include disconnected sets here (a stronger finite check).
    """
    masks = range(1 << w)

    @lru_cache(None)
    def below(a, b):
        left, right = b << 1, b >> 1
        one = (left & right) | (a & (left | right))
        if b & ~(left | right | a):
            return ()  # some vertex would need two neighbours below
        need = b & ~one
        return tuple(c for c in masks if (c & need) == need)

    blocks = {tuple([0] * i + [7 << j] * 3 + [0] * (h - i - 3))
              for i in range(h - 2) for j in range(w - 2)}
    total = exceptional = 0

    def search(rows, a, b, s, r, c):
        nonlocal total, exceptional
        if len(rows) == h:
            if not s or 0 not in below(a, b):
                return
            d = s - r - c.bit_count()
            require(d >= 4 or (d == 3 and rows in blocks), (rows, d))
            total += 1
            exceptional += int(d == 3)
            return
        for z in below(a, b):
            search(rows + (z,), b, z, s + z.bit_count(), r + z.bit_count() % 2, c ^ z)

    search((), 0, 0, 0, 0, 0)
    require(exceptional == len(blocks), "some 3x3 not counted")
    print(f"Planar {h} x {w}: {total} nonempty admissible subsets; {exceptional} exceptions, all 3 x 3.")


def bits(mask):
    while mask:
        v = mask & -mask
        mask -= v
        yield v.bit_length() - 1


def exact_test(m, n):
    """Search for any partition with STRICTLY MORE than the witness count.

    In a counterexample all classes may be taken connected. Each contains
    >=4 vertices (the torus here is triangle-free). Generate every connected
    candidate class up to the implied maximum size by one-vertex growth.
    Search by exact cover, branching on the least uncovered vertex.
    """
    require(min(m, n) >= 4, "triangle-free case only")
    count = verify(construct(m, n))[0]
    N = m * n
    bound = N - 4 * count
    target = count + 1
    adj = [sum(1 << (((i + a) % m) * n + (j + b) % n)
               for a, b in ((-1, 0), (0, 1), (1, 0), (0, -1)))
           for i in range(m) for j in range(n)]
    by_min = [[] for _ in adj]
    layer = {1 << v for v in range(N)}
    for s in range(1, bound + 1):
        nxt = set()
        for x in layer:
            if s >= 4 and all((adj[v] & x).bit_count() >= 2 for v in bits(x)):
                by_min[next(bits(x))].append(x)
            if s < bound:
                frontier = 0
                for v in bits(x):
                    frontier |= adj[v]
                for v in bits(frontier & ~x):
                    nxt.add(x | (1 << v))
        layer = nxt

    @lru_cache(None)
    def feasible(rest, need):
        if rest == 0:
            return need <= 0
        if rest.bit_count() < 4 * need:
            return False
        for part in by_min[next(bits(rest))]:
            if (rest & part) == part and feasible(rest ^ part, need - 1):
                return True
        return False

    require(not feasible((1 << N) - 1, target), ("larger partition exists", m, n))
    print(f"Exact cover {m} x {n}: maximum {count}; {sum(map(len, by_min))} candidate classes; "
          f"{feasible.cache_info().currsize} states.")


def perm_test():
    """Independent enumeration of the possible holes in a 9 x 9 macro board.

    Row 0 has hole 0 after rotating the columns. Each other row has a
    different hole. The complement of a hole in a cyclic row is an even
    path, so the adjacent pairs are forced. Similarly for columns.
    The two forced partner maps must commute to give 2 by 2 squares.
    """
    k = 9

    def compatible(p):
        inv = [0] * k
        for i, j in enumerate(p):
            inv[j] = i

        def step(t, hole):
            return (t + (1 if (t - hole) % k % 2 else -1)) % k

        for i, hole in enumerate(p):
            for j in range(k):
                if j == hole:
                    continue
                u, v = step(i, inv[j]), step(j, hole)
                if p[u] == v or step(u, inv[v]) != i or step(v, p[u]) != j:
                    return False
        return True

    survivors = set()
    checked = 0
    for tail in permutations(range(1, k)):
        p = (0,) + tail
        checked += 1
        if compatible(p):
            survivors.add(p)
    slopes = (2, 4, 5, 7)
    require(survivors == {tuple(a * i % k for i in range(k)) for a in slopes}, survivors)
    print(f"Hole enumeration: {checked} normalized permutations -> slopes {slopes}.")
    print(f"Optimal partitions at fixed coordinates, ignoring colour names: {9*k*len(survivors)}.")


if __name__ == "__main__":
    check_csv()
    perm_test()
    planar()
    for dims in [(4, 5), (5, 5), (5, 6), (5, 7), (6, 7), (7, 7)]:
        exact_test(*dims)
    test_range()
    print("PASS: all finite tests completed. See the mathematical proof for the general bound.")
