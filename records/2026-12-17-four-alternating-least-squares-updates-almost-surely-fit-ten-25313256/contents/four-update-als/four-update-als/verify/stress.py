"""Independent reconstructions, boundary inputs, corruptions and tie control."""

import copy
import subprocess
import sys
from dataclasses import replace
from fractions import Fraction as Q
from itertools import permutations
from pathlib import Path
from random import Random

import als
import check
import direct

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def same_steps(history, expected):
    assert len(history) == len(expected) + 1
    for i, cols in enumerate(expected):
        mode = 2 if i == len(expected)-1 else i % 2
        assert history[i+1][mode] == cols


def independent():
    counts = {"plain": 0, "four": 0}
    for method, t, r, start in check.trials():
        run = als.fit(t, r, start, method=method, trace=True)
        assert run.exact and not run.fallback
        other = direct.plain if method == "plain" else direct.four
        same_steps(run.history, other(t, r, start))
        counts[method] += 1
    assert counts == {"plain": 11, "four": 17}
    print("Independent exact four-update reconstructions:", counts["four"])
    print("Independent exact coordinate-subset reconstructions:", counts["plain"])


def active_terms():
    # A successful rational input from the independent manuscript review.
    # The field minimum for almost every draw need not hold pointwise.
    eye = [[int(i == j) for i in range(3)] for j in range(3)]
    t = check.tensor(eye, [[1, 1, 1], [1, 3, 2], [5, 4, 2]],
                     [[4, 4, 4], [-4, -2, -1], [1, 3, 4]])
    start = als.coordinate(3, 3, (0, 0, 0))
    counts = {4: 0, 5: 0}
    for cols in permutations(start.second):
        for g, h in permutations(start.second, 2):
            frames = als.Frames(start.first, list(cols), g, h)
            run = als.fit(t, 3, frames, trace=True)
            assert run.exact and not run.fallback
            same_steps(run.history, direct.four(t, 3, frames))
            counts[check.nonzero_terms(run.factors)] += 1
    assert counts == {4: 2, 5: 34}


def boundaries():
    # The exceptional first extraction denominator at node 3/4.
    for n in (2, 3):
        a = [[1, 0], [0, 1], [0, 0]][:n]
        b = [[1, 2], [3, 5], [0, 0]][:n]
        c = [[1, 1], [2, 3], [1, 0]][:n]
        frames = als.coordinate(n, 2, (0, 0, 0))
        t = check.tensor(a, b, c)
        run = als.fit(t, 2, frames)
        assert run.fallback == 2 and run.exact == (n == 2)
        assert direct.stationary(t, run.factors, 1) == 10 * (n - 2)
        assert check.nonzero_terms(run.factors) == 4
    # The exceptional second extraction denominator at node 1/2.
    t = check.tensor(a, [[1, 1], [100, 81], [0, 0]], c)
    run = als.fit(t, 2, frames)
    assert run.fallback == 3 and not run.exact
    assert direct.stationary(t, run.factors, 0) == 10001
    # On either side of the first exception use an exact, very small perturbation.
    for sign in (-1, 1):
        t = check.tensor(a, [[1, 2], [3, 5 + Q(sign, 10**40)], [0, 0]], c)
        run = als.fit(t, 2, frames)
        assert run.exact and not run.fallback
        assert direct.stationary(t, run.factors, 2) == 0
    # Repeated poles, a missing g coefficient, and a wholly zero input.
    t = check.tensor(a, [[1, 2], [3, 2], [0, 1]], [[1, 2], [2, 4], [1, 0]])
    run = als.fit(t, 2, frames)
    assert run.fallback == 4 and direct.stationary(t, run.factors, 2) == Q(37492, 5543)
    t = check.tensor(a, b, [[0, 1], [2, 3], [1, 0]])
    run = als.fit(t, 2, frames)
    assert run.fallback == 2 and direct.stationary(t, run.factors, 1) == 10
    t = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    run = als.fit(t, 2, frames)
    assert run.fallback == 2 and run.exact and direct.stationary(t, run.factors, 1) == 0
    # A fixed tensor with three pairwise nonproportional columns in a plane.
    eye = [[int(i == j) for i in range(3)] for j in range(3)]
    t = check.tensor(eye, eye, [[1, 0, 1], [0, 1, 1], [0, 0, 0]])
    start = als.grid(3, 3, Random(13))
    run = als.fit(t, 3, start, trace=True)
    check.verify_history(t, 3, start, "four", run)
    assert direct.four(t, 3, start)[3] == run.factors[2]
    print("Boundary inputs checked, including both extraction failures and tied poles")


def minimum_norm(tensor, factors, mode):
    """Select the minimum Euclidean norm among the mode minimizers.

    Factor the design as E times R with independent columns in E.
    Project the response on E and solve the remaining row constraints
    using the duals of the independent rows of R.
    """
    left, right = (factors[i] for i in range(3) if i != mode)
    design = [[a * b for a in x for b in y] for x, y in zip(left, right)]
    idx = als.independent(als.transpose(design))
    basis = [design[i] for i in idx]
    assert basis
    transform = direct.exact_fit(design, basis)
    rhs = als.transpose(als.unfold(tensor, mode))
    coords = direct.apply(rhs, direct.duals(basis))
    x = direct.apply(als.transpose(coords), als.transpose(direct.duals(transform)))
    new = tuple(x if i == mode else a for i, a in enumerate(factors))
    return new, len(idx), direct.stationary(tensor, new, mode)


def tie_control():
    r = 4
    eye = [[int(i == j) for i in range(r)] for j in range(r)]

    def powers(s):
        return [[(s + j)**i for j in range(r)] for i in range(r)]

    t = check.tensor(eye, powers(1), powers(2))
    start = als.coordinate(r, r, (0, 0, 0))
    run = als.fit(t, r, start, trace=True)
    errors = check.verify_history(t, r, start, "four", run)
    assert errors[2] == errors[3] > 0
    factors = run.history[0]
    ranks = []
    for mode in (0, 1, 0, 2):
        factors, rank, loss = minimum_norm(t, factors, mode)
        ranks.append(rank)
    assert ranks == [8, 8, 8, 12]
    assert loss > 0 and not als.reproduces(t, factors)
    print("Rank-four control: the minimum-norm rule leaves positive error after four updates")


def mutations():
    r, n = 3, 4
    t = check.sample(n, r)
    start = als.coordinate(n, r, (0, 0, 0))
    good = als.fit(t, r, start, trace=True)
    check.verify_history(t, r, start, "four", good)
    removed = replace(good, history=good.history[:2] + good.history[3:])
    changed = copy.deepcopy(good)
    changed.history[1][0][0][1] += Q(1, 7)
    last = copy.deepcopy(good)
    last.factors[2][-1][1] -= 1
    altered = copy.deepcopy(good)
    old = altered.history[2]
    wrong = copy.deepcopy(old[0])
    wrong[1][0] -= 5
    altered.history[2] = (wrong, old[1], old[2])
    rejected = 0
    for bad in (removed, changed, last, altered):
        try:
            check.verify_history(t, r, start, "four", bad)
        except AssertionError:
            rejected += 1
    # The wrong pairing must fail an exact expansion, even when both lists exist.
    try:
        direct.four(t, r, start, reverse=True)
    except (AssertionError, ValueError):
        rejected += 1
    # Change the weights of the last marked Y update. The primary objective
    # and final exactness can miss this change. Compare the actual columns.
    run = als.fit(t, r, start, method="plain", trace=True)
    _, steps = als.schedule(r, start, method="plain")
    hist = run.history[:-2]
    step = steps[-2]
    assert step.mode == 1 and len(step.bases) == 5
    w, support = step.bases[-1]
    changed = replace(step, bases=step.bases[:-1] + [(w + Q(1, 97), support)])
    for op in (changed, steps[-1]):
        state, flagged, _ = als.update(t, hist[-1], op)
        assert not flagged
        hist.append(state)
    assert als.reproduces(t, hist[-1])
    try:
        same_steps(hist, direct.plain(t, r, start))
    except AssertionError:
        rejected += 1
    assert rejected == 6
    print(f"Rejected mutations: {rejected}")


def refuse_optimization():
    for file in ("als.py", "check.py", "direct.py", "stress.py"):
        proc = subprocess.run([sys.executable, "-O", str(Path(__file__).with_name(file))],
                              capture_output=True, text=True, timeout=20)
        assert proc.returncode != 0 and "Verification requires assertions" in proc.stderr
    print("All four Python files refused optimized execution")


if __name__ == "__main__":
    independent()
    active_terms()
    boundaries()
    tie_control()
    mutations()
    refuse_optimization()
