"""Independently check the two-band diagram on small finite tori.

All kernels are literal arrays, convolution is summed over each ordered
pair of nonzero entries, and the distinguishing tag is 0. Every binary
labelling of the indicated tori is tried against every pair of binary
nearest-neighbour relations. No floating-point arithmetic is used.
"""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise SystemExit("Python assertions required")

tags = set(range(13))
A = {1, 2, 4, 5, 6, 7}
B = tags - A - {0}
minus = lambda X: {-x % 13 for x in X}


def check_shape(w, h):
    cells = list(product(range(w), range(h)))
    keys = [(p, t) for p in cells for t in range(13)]
    loc = dict(zip(keys, range(len(keys))))
    E, N = (1, 0), (0, 1)

    def move(p, v):
        return ((p[0] + v[0]) % w, (p[1] + v[1]) % h)

    sums = [[loc[(move(p, q), (i + j) % 13)] for q, j in keys] for p, i in keys]

    @lru_cache(maxsize=None)
    def add(x, y):
        return bytes(min(2, a + b) for a, b in zip(x, y))

    @lru_cache(maxsize=None)
    def mul(x, y):
        rows = bytearray(len(keys))
        nonzero = [(j, b) for j, b in enumerate(y) if b]
        for i, a in enumerate(x):
            if a:
                for j, b in nonzero:
                    t = sums[i][j]
                    rows[t] = min(2, rows[t] + a * b)
        return bytes(rows)

    def sub(x, y):
        return bytes(max(0, a - b) for a, b in zip(x, y))

    def band(C):
        return bytes(2 * (t in C) for p, t in keys)

    def delta(s):
        return bytes(move(p, s) == (0, 0) and t == 0 for p, t in keys)

    zero, one, fog = band(set()), delta((0, 0)), band(tags)
    a, b, u, v = map(band, (A, B, minus(B), minus(A)))
    T = add(u, v)
    assert add(T, T) == T
    M = {s: (add(delta(s), a), add(delta(s), b)) for s in (E, N)}
    positive = (a, b, *M[E], *M[N])
    assert all(mul(x, y) == fog for x, y in product(positive, repeat=2))
    for s, (m, l) in M.items():
        assert add(m, b) == add(l, a)
        assert add(T, mul(m, u)) == add(T, mul(l, v)) == T
        assert sub(m, a) == sub(l, b) == delta(s)
        assert mul(sub(m, a), T) == T

    checked, accepted = 0, 0
    census = None
    for colors in product(range(2), repeat=w*h):
        c = dict(zip(cells, colors))
        P = [add(u, bytes(t == 0 and c[p] == i for p, t in keys)) for i in range(2)]
        W = add(*P)
        z = add(T, W)
        assert add(z, z) != z and add(T, mul(a, W)) == T
        negative = (u, v, *P)
        assert all(mul(x, y) == fog for x, y in product(negative, repeat=2))
        assert all(mul(fog, x) == fog for x in positive + negative)
        # Product of the two sides computes all pair codes.
        basis = {fog} | {mul(x, y) for x in (one, *positive) for y in (one, *negative)}
        assert len(basis) <= 7 * len(P) + 22
        assert all(mul(x, x) == fog for x in basis if x != one)
        if len(cells) <= 4 and colors == tuple((i + j) % 2 for i, j in cells):
            # Literal generated semiring, obtained by independently choosing
            # each clipped digit coefficient on the palette of basis words.
            carrier = {zero}
            for x in sorted(basis):
                carrier |= {add(x, y) for y in carrier} | {add(add(x, x), y) for y in carrier}
            assert all(mul(x, y) in carrier for x, y in product(basis, repeat=2))
            assert all(add(x, y) in carrier for x, y in product(basis, carrier))
            assert all(mul(x, x) == mul(mul(x, x), x) for x in carrier)
            census = (len(basis), len(carrier))
        marks = {}
        legal = {}
        for s in (E, N):
            m, _ = M[s]
            assert add(T, mul(m, W)) == z
            for i in range(2):
                next_state = mul(m, P[i])
                assert all(next_state[loc[(p, 0)]] == (c[move(p, s)] == i) for p in cells)
            for bit in range(16):
                def ok(x, y):
                    return bit >> (2 * x + y) & 1
                legal[s, bit] = all(ok(c[p], c[move(p, s)]) for p in cells)
                same = True
                for i in range(2):
                    D = zero
                    for j in range(2):
                        if ok(j, i):
                            D = add(D, P[j])
                    bound = add(T, add(D, D))
                    same &= add(bound, mul(m, P[i])) == bound
                marks[s, bit] = same
                assert marks[s, bit] == legal[s, bit]
        for H, V in product(range(16), repeat=2):
            fits = marks[E, H] and marks[N, V]
            assert fits == (legal[E, H] and legal[N, V])
            accepted += fits
            checked += 1

    print(f"{w} x {h}: labellings={2**len(cells)}, marked rule pairs={accepted}/{checked}"
          + (f", checkerboard palette/source={census[0]}/{census[1]}" if census else ""))
    return checked, accepted


if __name__ == "__main__":
    for X, Y in product((A, B), repeat=2):
        assert {(x + y) % 13 for x in X for y in Y} == tags
    assert 0 not in {(x - y) % 13 for x in A for y in B}
    print("Four full sumsets and opposite-sign exclusion verified.")
    tests = [check_shape(w, h) for w, h in ((1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2))]
    assert sum(t[0] for t in tests) == 154 * 256
    print("PASS: 154 binary labellings, 39,424 exact two-rule comparisons.")
