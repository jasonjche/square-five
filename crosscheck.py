"""Enumerate by differences of two squares, independently of the Lean bitsets."""
from collections import defaultdict
from itertools import combinations
from math import isqrt

LIMIT = 5 * 33842
A = (-4878, 4978, 6903, 12978, 31122)
B = (-5998, 7847, 9842, 11474, 30962)
C = (-2158, 2258, 4967, 19058, 33842)


def edges(row):
    return [i + j for i, j in combinations(row, 2)]


def search():
    # With Z=u+v and P,Q,R=u+w,u+x,u+y, we have
    # 0 <= Z < P < Q < R and 2S = 2(P+Q+R)+3d-Z, d=v-u.
    # Thus R < S, 3d < 2S. Group possible P,Q,R by d.
    by_gap = defaultdict(list)
    max_gap = 2 * LIMIT // 3
    for a in range(1, isqrt(LIMIT) + 1):
        for t in range(a + 1, isqrt(a*a + max_gap) + 1):
            by_gap[t*t - a*a].append(a*a)
    squares = {t*t for t in range(isqrt(2*LIMIT + max_gap) + 1)}
    for d, pool in by_gap.items():
        if len(pool) < 3:
            continue
        for p, q in combinations(pool[:-1], 2):
            for z in range(d % 2, isqrt(p), 2):
                shift = d - z*z
                if p + q + shift not in squares:
                    continue
                for r in pool:
                    if q >= r or 2*(p+q+r) + 3*d - z*z > 2*LIMIT:
                        continue
                    if p+r+shift in squares and q+r+shift in squares:
                        u = -shift // 2
                        yield (u, u+d, p-u, q-u, r-u)


def energy(row, exponent):
    return sum(s**exponent for s in edges(row))


def tails(row):
    return [sum(row[-k:]) for k in range(1, 6)]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the checks.")
    rows = sorted(search(), key=sum)
    assert len(rows) == len(set(rows)) == 8
    assert rows[:3] == [A, B, C]
    for row in rows:
        assert tuple(sorted(set(row))) == row and sum(row) <= LIMIT
        assert all(isqrt(s)**2 == s for s in edges(row))
        print(sum(row), row, tails(row))
    for row in (A, B):
        assert all(x <= y for x, y in zip(tails(row), tails(C)))
    for row in rows[3:]:
        assert all(x > y for x, y in zip(tails(row), tails(C)))
    for p in range(1, 17):
        winner = A if p <= 11 else B
        assert all(energy(winner, p) < energy(row, p) for row in rows if row != winner)
        if p in (11, 12):
            print(f"p={p}, E(A)-E(B) = {energy(A, p) - energy(B, p)}")
    assert max(edges(B)) == 42436 < max(edges(A)) == 44100
    assert energy(B, 16) < 44100**16
    print("All finite cross-checks passed.")


if __name__ == "__main__":
    main()
