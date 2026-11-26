"""Check the linear identities for the four-qubit pair proof and test its spectrum.

Run with Python and NumPy. The matrix-unit checks use signed integer arithmetic.
The final prefix checks are numerical and do not establish the theorem.
"""
from itertools import combinations

import numpy as np


def tensor(factors):
    out = np.array([[1]])
    for factor in factors:
        out = np.kron(out, factor)
    return out


def cut_table(kept):
    rest = tuple(i for i in range(4) if i not in kept)
    table = np.arange(16).reshape((2,)*4).transpose(kept + rest)
    table = table.reshape(2**len(kept), 2**len(rest))
    return table, np.argsort(table.ravel())


CUTS = {s: cut_table(s) for m in range(1, 4) for s in combinations(range(4), m)}
ID = np.eye(16, dtype=int)
I2 = np.eye(2, dtype=int)
FLIP = np.array([[0, 1], [-1, 0]])
GLOBAL_FLIP = tensor([FLIP]*4)
PAULI = (I2, np.array([[0, 1], [1, 0]]), FLIP, np.diag([1, -1]))
LOCAL_PAULI = [[tensor([p if j == i else I2 for j in range(4)]) for p in PAULI]
               for i in range(4)]


def embed_marginal(rho, kept, outside):
    table, undo = CUTS[kept]
    keep_dim, rest_dim = table.shape
    grouped = rho[np.ix_(table.ravel(), table.ravel())]
    marginal = grouped.reshape(keep_dim, rest_dim, keep_dim, rest_dim).trace(axis1=1, axis2=3)
    return np.kron(marginal, outside)[np.ix_(undo, undo)]


def layer(rho, m, outside):
    return sum(embed_marginal(rho, s, outside) for s in combinations(range(4), m))


def exact_identities():
    for row in range(16):
        for col in range(16):
            unit = np.zeros((16, 16), dtype=int)
            unit[row, col] = 1
            y = layer(unit, 1, np.eye(8, dtype=int))
            x = layer(unit, 2, np.eye(4, dtype=int))
            w = layer(unit, 3, I2)
            result = GLOBAL_FLIP @ unit.T @ GLOBAL_FLIP.T
            assert np.array_equal(result, unit.trace()*ID - y + x - w + unit)
            for i, pauli in enumerate(LOCAL_PAULI):
                kept = tuple(j for j in range(4) if i != j)
                twirled = sum(p @ unit @ p.T for p in pauli)
                assert np.array_equal(twirled, 2*embed_marginal(unit, kept, I2))


def numerical_prefixes():
    rng = np.random.default_rng(260411)
    product = np.diag([1]+[0]*15)
    ghz = np.zeros(16)
    ghz[[0, 15]] = 1/np.sqrt(2)
    states = [product, np.outer(ghz, ghz)]
    for rank in (1, 2, 8):
        for _ in range(12):
            sample = rng.normal(size=(16, rank)) + 1j*rng.normal(size=(16, rank))
            rho = sample @ sample.conj().T
            states.append(rho / rho.trace())
    u, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2)))
    for a in (0.5, 0.57, 0.8, 0.99, 1.0):
        b = 1-a
        q = u @ np.diag([a, b]) @ u.conj().T
        expected = np.array([a*a]+[a*b/2]*4+[b*b/6]*6+[0]*5)
        aligned_vector = tensor([u[:, [0]]]*4)
        aligned = aligned_vector @ aligned_vector.conj().T
        for rho in [*states, aligned]:
            h = layer(rho, 2, np.kron(q, q)) / 6
            spec = np.linalg.eigvalsh(h)[::-1]
            assert np.all(spec.cumsum() <= expected.cumsum() + 1e-12)
            if rho is aligned:
                assert np.allclose(spec, expected, rtol=0, atol=1e-12)
    return (len(states)+1)*5


if __name__ == '__main__':
    exact_identities()
    cases = numerical_prefixes()
    print('256/256 spin-flip identities and 1024/1024 local Pauli identities passed exactly.')
    print(f'All 16 spectral prefixes passed for {cases} numerical inputs and replacement states.')
