"""Deliberate failures and exhaustive small endpoint checks. No saved conclusions."""
import itertools
import subprocess
import sys
from fractions import Fraction as Q
from math import prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

root = Path(__file__).resolve().parent


def reject(args, text):
    out = subprocess.run([sys.executable, "-I", "-B", *args], cwd=root,
                         text=True, capture_output=True, timeout=25)
    assert out.returncode != 0 and text in out.stderr, (args[:1], out.stderr[-350:])


def corrupt(name, old, new):
    src = (root/name).read_text()
    assert src.count(old) == 1
    reject(["-c", src.replace(old, new)], "AssertionError")


def hinge(v, t):
    a, b = t.numerator, t.denominator
    return Q(sum(max(i*b-a, 0) for i in v), b)


def test(x, y, t, m, edge):
    d = hinge(y, t)-hinge(x, t)
    for n in (2, 3):
        xp = [prod(w) for w in itertools.product(x, repeat=n)]
        yp = [prod(w) for w in itertools.product(y, repeat=n)]
        s = t*edge**(n-1)
        assert hinge(yp, s)-hinge(xp, s) == n*(m*edge)**(n-1)*d


def small():
    groups = {}
    for v in itertools.combinations_with_replacement(range(6), 5):
        groups.setdefault(sum(v), []).append(v[::-1])
    above = below = 0
    for block in groups.values():
        for x, y in itertools.permutations(block, 2):
            changes = [i for i in range(5) if x[i] != y[i]]
            i, j = min(changes), max(changes)
            if x[i] >= y[i] or x[j] <= y[j]:
                continue
            if x[0] == y[0] and x.count(y[0]) == y.count(y[0]):
                m = y.count(y[0])
                a = y[i]
                t = Q(a*y[m], y[0])
                for s in (t, (t+a)/2):
                    test(x, y, s, m, y[0])
                    above += 1
            if x.count(0) == y.count(0):
                b = min(k for k in y if k)
                m = y.count(b)
                if min(k for k in x if k) != b or x.count(b) != m:
                    continue
                v = y[j]
                t = Q(v*min(k for k in y if k > b), b)
                for s in (t, (t+v)/2):
                    test(x, y, s, m, b)
                    below += 1
    # Eligible ends: 268 with a tied largest entry and 94 with a tied smallest one, two thresholds each.
    assert (above, below) == (2*268, 2*94), (above, below)
    print(f"Length-five entries 0 to 5, endpoint tests at two and three copies: {above} upper, {below} lower.")


def padded():
    # Input rank 5 > target rank 4, tied largest entry: catalysis works, no number of copies does.
    x, y, c = (20, 8, 8, 2, 2), (20, 10, 5, 5, 0), (3, 2)
    xc = sorted((a*b for a in x for b in c), reverse=True)
    yc = sorted((a*b for a in y for b in c), reverse=True)
    assert sum(xc) == sum(yc) and all(s <= t for s, t in zip(itertools.accumulate(xc), itertools.accumulate(yc)))
    assert sum(x) == sum(y) and x[1]+x[2] > y[1]+y[2]
    for n in range(1, 7):
        xp = [prod(w) for w in itertools.product(x, repeat=n)]
        yp = [prod(w) for w in itertools.product(y, repeat=n)]
        assert hinge(yp, Q(5*20**(n-1)))-hinge(xp, Q(5*20**(n-1))) == -n*20**(n-1)
    print("Padded target (20,10,5,5,0): catalyst (3,2) works; deficit -n*20^(n-1) at threshold 5*20^(n-1) for n = 1..6.")


def main():
    for name in ("stress.py", "check.py", "verify.py"):
        reject(["-O", name], "Verification requires assertions")
    reject(["check.py", "--mutate"], "AssertionError: ('endpoint'")
    corrupt("check.py", "Q(625, 7)", "Q(624, 7)")
    corrupt("check.py", "n*(b*m)**(n-1)", "n*b**(n-1)")
    corrupt("verify.py", "20166043", "20166044")
    corrupt("verify.py", "Q(y[i]*50, first)", "Q(y[i]*49, first)")
    print("Rejected a wider window, shifted cutoff, missing multiplicity, altered table entry, changed ratio and three optimized runs.")
    small()
    padded()


if __name__ == "__main__":
    main()
