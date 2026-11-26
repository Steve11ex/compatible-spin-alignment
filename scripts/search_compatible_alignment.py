"""Search finite cases of Song--Chen Conjecture 2. NumPy, deterministic seeds."""
import argparse
import itertools
import numpy as np


class ReplacementMixture:
    def __init__(self, n, probabilities):
        self.n = n
        self.q = np.asarray(probabilities, dtype=float)
        d = len(self.q)
        N = d**n
        self.size = N
        self.labels = np.array(list(itertools.product(range(d), repeat=n)))
        self.sites = []
        self.target = []
        for mask in range(1 << n):
            left = [i for i in range(n) if mask >> i & 1]
            right = [i for i in range(n) if not mask >> i & 1]
            order = left + right
            ix = np.arange(N).reshape([d]*n).transpose(order).reshape(d**len(left), -1)
            env = np.prod(self.q[self.labels[ix[0]][:,right]], axis=1)
            self.sites.append((ix, env, np.argsort(ix.ravel())))
            self.target.append(np.all(self.labels[:, left] == 0, axis=1) *
                               np.prod(self.q[self.labels[:, right]], axis=1))
        self.target = np.array(self.target)

    def terms(self, psi):
        result = []
        for ix, env, undo in self.sites:
            mat = psi[ix]
            marginal = mat @ mat.conj().T
            block = np.kron(marginal, np.diag(env))
            result.append(block[np.ix_(undo, undo)])
        return np.array(result)

    def dual(self, frame, weights):
        out = np.zeros((self.size, self.size), dtype=complex)
        for w, (ix, env, undo) in zip(weights, self.sites):
            if w < 1e-14:
                continue
            data = frame[ix]
            part = np.einsum('aek,bek,e->ab', data, data.conj(), env)
            block = np.kron(part, np.eye(len(env)))
            out += w * block[np.ix_(undo, undo)]
        return out

    def target_sum(self, w, k):
        return np.sort(w @ self.target)[-k:].sum()


def random_vector(size, rng):
    v = rng.normal(size=size) + 1j*rng.normal(size=size)
    return v / np.linalg.norm(v)


def experiment(n, d, count, iterations, seed):
    rng = np.random.default_rng(seed)
    best = -np.inf
    N = d**n
    for t in range(count):
        q = np.full(d, 1/d) if t % 3 == 0 else np.sort(rng.dirichlet(np.full(d, 1.5)))[::-1]
        ch = ReplacementMixture(n, q)
        w = rng.gamma(rng.choice([0.35, 1., 4.]), 1., 1 << n)
        w[0] = w[-1] = 0
        if t % 4 in (1, 2):
            w[rng.random(len(w)) < 0.45] = 0
        if t % 4 == 3:
            w = np.array([float(i.bit_count() == n-1) for i in range(1 << n)])
        if w.sum() == 0:
            w[1] = 1
        w /= w.sum()
        k = rng.integers(2, N)
        psi = random_vector(N, rng)
        for step in range(iterations + 1):
            terms = ch.terms(psi)
            vals, vec = np.linalg.eigh(np.einsum('s,sab->ab', w, terms))
            diff = vals[-k:].sum() - ch.target_sum(w, k)
            best = max(best, diff)
            if diff > 1e-8:
                print('POSSIBLE VIOLATION', n, d, t, k, diff, q.tolist(), w.tolist(), psi.tolist(), flush=True)
                return
            if step == iterations:
                break
            frame = vec[:,-k:]
            psi = np.linalg.eigh(ch.dual(frame, w))[1][:,-1]
            if step % 4 == 1 and t % 4 != 3:
                # Try secondary weight choices against this same Ky Fan witness.
                scores = np.einsum('aK,sab,bK->s', frame.conj(), terms, frame).real
                trials = rng.dirichlet(0.25 + 22*w, size=40)
                trials = np.vstack([w, trials])
                gaps = trials @ scores - np.sort(trials @ ch.target, axis=1)[:,-k:].sum(axis=1)
                w = trials[np.argmax(gaps)]
    print(f'n={n} d={d} starts={count} updates={iterations} seed={seed} largest signed gap={best:.9g}', flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    for name, default in [('n',3),('d',2),('count',400),('iterations',15),('seed',34117)]:
        p.add_argument('--'+name, type=int, default=default)
    experiment(**vars(p.parse_args()))
