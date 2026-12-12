#!/usr/bin/env python3
"""Independent cross-checks for Theorem 2. Python 3.10+, standard library.

No colouring generator or slope formula is used to enumerate candidates.
(1) On the 27 x 27 fine board, enumerate all normalized ways to place the
nine 3 x 3 squares after fixing their two triple phases. Derive 2 x 2 pieces
by matching the remaining vertices in each fine row and fine column.
(2) On coarse boards, count closed walks in an independent transfer graph.
"""
from hashlib import sha256
from itertools import combinations, permutations
from math import isqrt
from struct import pack


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def line(hole):
    """The only adjacent pairing on a 27-cycle minus three consecutive cells."""
    mate = [-1] * 27
    for start in range(hole + 3, hole + 27, 2):
        a, b = start % 27, (start + 1) % 27
        mate[a], mate[b] = b, a
    return mate


def fine_completion(permutation, phase_x=0, phase_y=0):
    """Return one canonical partition digest, or None if the forced pairs conflict."""
    h = [None] * 27
    v = [None] * 27
    big = {}
    for row, col in enumerate(permutation):
        a, b = 3 * row + phase_x, 3 * col + phase_y
        for di in range(3):
            h[(a + di) % 27] = line(b)
            v[(b + di) % 27] = line(a)
            for dj in range(3):
                big[((a + di) % 27, (b + dj) % 27)] = row
    blocks = {}
    result = []
    for x in range(27):
        for y in range(27):
            u, w = v[y][x], h[x][y]
            if u < 0 or w < 0:
                check(u == w == -1 and (x, y) in big, "hole inconsistency")
                key = ("large", big[x, y])
            else:
                if v[w][x] != u or h[u][y] != w:
                    return None
                # Two commuting involutions make a single 2 by 2 orbit.
                key = ("small", min(x, u), min(y, w))
            result.append(blocks.setdefault(key, len(blocks)))
    check(len(blocks) == 171, "fine size")
    return sha256(pack("<729H", *result)).hexdigest()


def fine_audit():
    valid = []
    for other in permutations(range(1, 9)):
        p = (0,) + other
        if fine_completion(p) is not None:
            valid.append(p)
    check(len(valid) == 4, valid)
    check(all(p == tuple(i * p[1] % 9 for i in range(9)) for p in valid), valid)
    print("Fine board: 40320 normalized permutations; surviving slopes:",
          [p[1] for p in valid])
    all_parts = set()
    for p in valid:
        for t in range(9):
            shifted = [(a + t) % 9 for a in p]
            for x in range(3):
                for y in range(3):
                    all_parts.add(fine_completion(shifted, x, y))
    check(None not in all_parts and len(all_parts) == 324, len(all_parts))
    print("Fine board: 324 distinct unlabelled partitions on fixed coordinates.")
    identity = sha256("\n".join(sorted(all_parts)).encode("ascii")).hexdigest()
    print("27x27 catalogue SHA-256:", identity)
    return identity


def transfer(q):
    """Calculate trace(A**k), where k = 4q+1, with integer arithmetic.

    A state records the q disjoint pairs of adjacent columns occupied by
    squares crossing a row boundary. If t_i is the number crossing boundary
    i, then t_{i-1}+t_i=2q, so t_i=q since k is odd. Neighbouring states
    must have disjoint supports, which is also sufficient. The k uncovered
    cells automatically have one per column by column parity.

    Rotation of all columns is free on states: an orbit with a nontrivial
    stabilizer of size d would have q starts in unions of d-orbits, whereas
    gcd(q,k)=1. Hence one start per rotation orbit suffices on the diagonal.
    """
    k = 4 * q + 1
    board = (1 << k) - 1

    def rot(x, shift=1):
        return ((x << shift) | (x >> (k - shift))) & board

    def normal(x):
        return min(rot(x, j) for j in range(k))

    reps = set()
    for xx in combinations(range(1, k - 1), q - 1):
        x = 1 + sum(1 << i for i in xx)
        if x & rot(x) == 0:
            reps.add(normal(x))
    states = [rot(a, r) for a in sorted(reps) for r in range(k)]
    index = {a: i for i, a in enumerate(states)}
    check(len(index) == len(states), "rotation orbit")
    adj = [[] for _ in states]
    for i, a in enumerate(states):
        spare = board ^ (a | rot(a))
        for hole in range(k):
            if not spare & (1 << hole):
                continue
            # Cut at the hole, then greedily pair each remaining path.
            mask = spare ^ (1 << hole)
            starts = 0
            for offset in range(1, k):
                j = (hole + offset) % k
                if mask & (1 << j):
                    pair = (1 << j) | (1 << ((j + 1) % k))
                    if mask & pair != pair:
                        break
                    mask ^= pair
                    starts |= 1 << j
            if mask == 0:
                adj[i].append(index[starts])
    for i, neighbours in enumerate(adj):
        check(len(neighbours) == len(set(neighbours)), "duplicate transition")
        check(all(i in adj[j] for j in neighbours), "nonreciprocal transition")
    trace = 0
    for i in range(0, len(states), k):
        counts = {i: 1}
        for _ in range(k):
            after = {}
            for a, value in counts.items():
                for b in adj[a]:
                    after[b] = after.get(b, 0) + value
            counts = after
        trace += k * counts.get(i, 0)
    divisors = sum(2 - int(j * j == q) for j in range(1, isqrt(q) + 1) if q % j == 0)
    check(trace == 2 * k * divisors, (q, trace))
    print(f"k={k}: {len(states)} boundary states; trace={trace}; "
          f"{9 * trace} partitions including both phase choices.")


if __name__ == "__main__":
    fine_audit()
    for parameter in range(2, 7):
        transfer(parameter)
