"""Reconstruct exact examples and check every full-mode update."""

from itertools import product
from random import Random

import als
import direct

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def tensor(a, b, c):
    """Provide a test tensor. The algorithms see none of its generating factors."""
    return [[[sum(x * y * z for x, y, z in zip(u, v, w)) for v in b] for u in a] for w in c]


def sample(n, r, seed=101):
    rng = Random(seed)
    return tensor(*[[[rng.randint(-17, 17) for _ in range(r)] for _ in range(n)]
                    for _ in range(3)])


def nonzero_terms(factors):
    return sum(all(any(v) for v in term) for term in zip(*factors))


def verify_history(t, r, frames, method, run):
    """Require every update, its full gradient, and the final exact equality."""
    mode_list = [0, 1, 0, 2] if method == "four" else [0, 1] * (4 * r - 1) + [2]
    width = (8 if method == "four" else 6) * r - 1
    assert run.fallback == 0 and run.exact
    assert len(run.history) == len(mode_list) + 1
    assert run.history[-1] == run.factors
    assert run.basic_solves == (8 * r + 3 if method == "four" else 52 * r - 9)
    old = run.history[0]
    assert old == als.schedule(r, frames, method)[0]
    errors = [direct.squared_error(direct.residual(t, old))]
    for step, mode in enumerate(mode_list, 1):
        state = run.history[step]
        assert len(state) == 3 and all(len(block) == width for block in state)
        for i in range(3):
            if i != mode:
                assert old[i] == state[i]
        errors.append(direct.stationary(t, state, mode))
        assert errors[-1] <= errors[-2]
        old = state
    assert errors[-1] == 0 and len(set(errors[2:-1])) == 1
    assert all(not any(v) for v in old[2][:width - (2 * r - 1)])
    assert nonzero_terms(old) <= 2 * r - 1
    return tuple(errors)


def trials():
    for n, r in ((2, 1), (2, 2), (3, 2), (4, 3), (5, 4)):
        t = sample(n, r)
        bit_options = product((0, 1), repeat=3) if (n, r) == (3, 2) else [(0, 0, 0)]
        for bits in bit_options:
            start = als.coordinate(n, r, bits)
            yield "four", t, r, start
            if r <= 3:
                yield "plain", t, r, start
        yield "four", t, r, als.grid(n, r, Random(101))


def main():
    counts = {"four": 0, "plain": 0}
    steps = bases = 0
    for method, t, r, start in trials():
        run = als.fit(t, r, start, method, trace=True)
        errors = verify_history(t, r, start, method, run)
        counts[method] += 1
        steps += len(errors) - 1
        bases += run.basic_solves
    assert counts == {"four": 17, "plain": 11}
    print(f"Exact tensor fits: {sum(counts.values())} ({counts['four']} four-update,"
          f" {counts['plain']} coordinate-subset)")
    print(f"Basic least-squares solutions checked: {bases}")
    print(f"Complete mode gradients checked: {steps}")


if __name__ == "__main__":
    main()
