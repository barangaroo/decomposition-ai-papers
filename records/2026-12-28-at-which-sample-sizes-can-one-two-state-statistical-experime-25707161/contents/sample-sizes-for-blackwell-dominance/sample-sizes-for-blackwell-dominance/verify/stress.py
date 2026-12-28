"""Adversarial checks of the construction, exact arithmetic and command interface."""
import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path
from itertools import product

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

from check import compare, multiply
from realize import realize
from verify import hist, sorted_order


def controls():
    for script in ("check.py", "verify.py", "stress.py", "realize.py"):
        r = subprocess.run([sys.executable, "-B", "-O", str(Path(__file__).with_name(script))],
                           capture_output=True, text=True)
        assert r.returncode and "Assertions required" in r.stderr
    r = subprocess.run([sys.executable, "-B", str(Path(__file__).with_name("check.py")), "--mutate"],
                       capture_output=True, text=True)
    assert r.returncode and "AssertionError" in r.stderr and "True, 3, True" in r.stderr
    # Dropping the rare-event weights in the stochastic pair with G={2}
    # makes size one succeed, despite 1 being outside the desired set.
    assert compare({1: 1, 3: 1}, {2: 1, 10: 1}, "cdf")
    assert not compare({1: 1, 3: 64}, {2: 8, 10: 57}, "cdf")
    # Testing labels in the example must count both normalization and direction.
    assert not compare({1: 24, 3: 21}, {0: 8, 2: 32, 4: 5}, "test")
    # A 50% perfect revelation in each state can simulate a noisy observation.
    p, q = [1, 0, 1], [0, 1, 1]
    rule = [7, 3, 5]  # numerators over 10 for producing the first output
    assert [sum(r*u for r, u in zip(law, rule)) for law in (p, q)] == [12, 8]
    # The overlap second moment goes the other way. The simulated rows are 3/5, 2/5.
    assert Q(1, 2) < Q(9, 10)+Q(4, 15)
    print("Optimized runs and the false size-three prediction rejected. Weight and support controls confirmed.")


def commands():
    for mode in ("test", "majorization", "cdf", "convex"):
        for G, want, tail in [([], [], None), ([1], [1, 2, 3, 4, 5], 1),
                              ([3, 3], [3], None), ([2, 5], [2, 4, 5], 4)]:
            z = realize(G, 5, mode)
            assert z["successes"] == want and z["all_sizes_from"] == tail
            if mode == "majorization":
                def law(name):
                    rows = [(v["value"], v["count"]) for v in z[name]]
                    assert sum(a*b for a, b in rows) == z["normalizer"]
                    return rows
                for n in range(1, 6):
                    x, y = [hist(law(name), n, True) for name in ("x", "y")]
                    assert sorted_order(x, y, largest=True) == (n in want)
    for g in range(2, 7):
        z = realize([g], 10)
        assert z["successes"] == list(range(g, 11, g))
        assert [len(z[side]["values"]) for side in ("left", "right")] == [3, 2]
        for side in ("left", "right"):
            a = z[side]
            assert sum(a["masses"]) == a["normalizer"]
            assert sum(a["second_masses"]) == a["second_normalizer"]
    print("Four output formats, empty and full sets, duplicate generators and five divisibility patterns confirmed.")


def joint_block(base):
    # An exact two-digit test of the smooth construction before taking limits.
    t, m, e = Q(1, 2**20), Q(1, 2**180), Q(1, 2**500)
    # G={2}, N<=3. Equal exponential means, including the shared end atom.
    w, R = 10, 30
    d = ((1+t*t-t)*base**w - base**3 - t*t*base + t*base**2)/(base**R-base**w)
    assert d > 0
    l = {0: m, 1: t*t, 3: 1, R: d+e}
    r = {0: m, 2: t, w: d+1+t*t-t, R: e}
    for j in (0, 1):
        assert sum(p*base**(i*j) for i, p in l.items()) == sum(p*base**(i*j) for i, p in r.items())
    def lower(z, k):
        return sum(m*(base**k-base**i) for i, m in z.items() if i < k)
    p, q = multiply(l, l), multiply(r, r)
    assert all(lower(p, k) >= lower(q, k) for k in p.keys() | q.keys())
    return l, r


def replay_two_digits():
    coarse = Q(4)
    noise = Q(2**18+1, 2**18)
    fine = noise**24
    assert fine**(90*16) < coarse
    assert noise**(3*8) == fine
    a, b = joint_block(coarse), joint_block(fine)

    def loss_at(index, n, limit, no_atom=False):
        # Independent words in the coarse, fine and common noise laws.
        la = {k: v for k, v in a[index].items() if k or not no_atom}
        lb = b[index]
        def power(z):
            return hist(list(z.items()), n)
        def contribution(i, j, k):
            ratio = coarse**i * noise**(24*j+k)
            return max(0, limit-ratio)
        return sum(x*y*z*contribution(i, j, k)
                   for (i, x), (j, y), (k, z) in product(
                       power(la).items(), power(lb).items(), power({0: 1, 1: 1}).items())
                   if coarse**i < limit)

    for n, limit in [(1, Q(2)**5), (3, noise**(24*6+12))]:
        assert loss_at(0, n, limit) < loss_at(1, n, limit)
    # Without the earlier shared atom the fine-scale witness disappears.
    assert loss_at(0, 3, limit, True) == loss_at(1, 3, limit, True) == 0
    print("Two rational scales, a shared end atom and common noise preserve both strict losses.")


def example_from_matrices():
    # Proposition 9 again, from the raw probability matrices only: R_P <= R_Q at every
    # kink of either product risk, with R_E(t) = sum over product signals of min(p, t q).
    from math import comb, prod
    from itertools import combinations_with_replacement as cwr
    P = [(Q(8, 45), Q(1, 27)), (Q(32, 45), Q(16, 27)), (Q(5, 45), Q(10, 27))]
    R = [(Q(8, 15), Q(2, 9)), (Q(7, 15), Q(7, 9))]
    def classes(E, n):
        out = []
        for word in cwr(range(len(E)), n):
            c = [word.count(i) for i in range(len(E))]
            mult = prod(comb(n - sum(c[:i]), c[i]) for i in range(len(E)))
            out.append((mult * prod(E[i][0]**c[i] for i in range(len(E))),
                        mult * prod(E[i][1]**c[i] for i in range(len(E)))))
        return out
    def risk(cl, t):
        return sum(min(p, t*q) for p, q in cl)
    wins = []
    for n in range(1, 9):
        a, b = classes(P, n), classes(R, n)
        assert sum(p for p, _ in a) == sum(q for _, q in a) == 1 == sum(p for p, _ in b)
        kinks = {p/q for p, q in a + b}
        if all(risk(a, t) <= risk(b, t) for t in kinks):
            wins.append(n)
    assert wins == [2, 4, 6, 7, 8], wins
    # A corrupted matrix (second row of P as 2, 15, 10 over 27) changes the answer at size two.
    Pbad = [(Q(8, 45), Q(2, 27)), (Q(32, 45), Q(15, 27)), (Q(5, 45), Q(10, 27))]
    a, b = classes(Pbad, 2), classes(R, 2)
    assert not all(risk(a, t) <= risk(b, t) for t in {p/q for p, q in a + b})
    print("Proposition 9 from the raw matrices: successes 2, 4, 6, 7, 8 through 8; corrupted matrix rejected.")


if __name__ == "__main__":
    controls()
    commands()
    example_from_matrices()
    replay_two_digits()
