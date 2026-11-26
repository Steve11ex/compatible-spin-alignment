"""Check the shared Ky Fan maximizing sets in the three-qubit proof with integers.

The inputs are the seven rescaled coefficients c,u1,u2,u3,v1,v2,v3.
The full-set term can be added separately at the root. No quantum spectral
inequality is assumed or tested here: this checks the combinatorial step.
"""
from functools import lru_cache
from itertools import product


SITES = (1, 2, 4)
SUPPORTS = (0, *SITES, *(7 ^ site for site in SITES))


def block(c=0, u=(0, 0, 0), v=(0, 0, 0)):
    return (c, *u, *v)


def at(i, value):
    return tuple(value if j == i else 0 for j in range(3))


def split(weights, k, p, q):
    """Return components summing to p * weights, with t = p / q."""
    c = p * weights[0]
    u = tuple(p * h for h in weights[1:4])
    v = tuple(p * h for h in weights[4:7])
    if k in (2, 3):
        matched = tuple(min(x, y) for x, y in zip(u, v))
        yield block(c)
        for i, h in enumerate(matched):
            yield block(u=at(i, h), v=at(i, h))
        yield block(u=tuple(x-h for x, h in zip(u, matched)))
        yield block(v=tuple(x-h for x, h in zip(v, matched)))
        return
    if k == 4:
        for i, x in enumerate(weights[1:4]):
            rest = sum(weights[1:4]) - x
            if p * x > q * rest:
                balanced = list(u)
                balanced[i] = q * rest
                pairs = list(v)
                pairs[i] = 0
                yield block(u=balanced)
                yield block(v=pairs)
                yield block(c, at(i, u[i]-balanced[i]), at(i, v[i]))
                return
    yield block(c)
    yield block(u=u)
    yield block(v=v)


def verify_ratio(p, q):
    # Integer matrix for q**3 times the aligned diagonal, calculated directly
    # from the incidence test S ∩ D = ∅ for each physical tensor summand.
    rows = []
    for d in range(8):
        level = d.bit_count()
        factor = p**level * q**(3-level)
        rows.append(tuple(0 if s & d else factor for s in SUPPORTS))

    @lru_cache(maxsize=None)
    def prefixes(w):
        diagonal = [sum(a*b for a, b in zip(row, w)) for row in rows]
        result = [0]
        for value in sorted(diagonal, reverse=True):
            result.append(result[-1] + value)
        return result

    checked = 0
    for w in product(range(3), repeat=7):
        comparator = prefixes(w)
        for k in range(1, 9):
            pieces = list(split(w, k, p, q))
            assert all(min(piece) >= 0 for piece in pieces)
            assert tuple(map(sum, zip(*pieces))) == tuple(p*x for x in w)
            # Each block belongs to one of the three analytically proven cases.
            for piece in pieces:
                c, u, v = piece[0], piece[1:4], piece[4:]
                is_layer = c == 0 and (not any(u) or not any(v))
                mixed_sites = {i for i in range(3) if u[i] or v[i]}
                assert is_layer or len(mixed_sites) <= 1
            value = sum(prefixes(piece)[k] for piece in pieces)
            assert value == p*comparator[k], (p, q, w, k, pieces, value)
            checked += 1
    return checked


if __name__ == '__main__':
    ratios = [(1, 4), (1, 2), (2, 3), (3, 4), (1, 1)]
    checks = sum(verify_ratio(p, q) for p, q in ratios)
    print(f'{checks} prefix checks passed with exact integer arithmetic.')
