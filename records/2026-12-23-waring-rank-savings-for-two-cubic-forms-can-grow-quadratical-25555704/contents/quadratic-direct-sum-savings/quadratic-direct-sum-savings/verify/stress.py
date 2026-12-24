"""Try to break the finite checks: replays, boundary cases, integer screens and mutations.

Run from verify/ with assertions enabled. Uses only the Python standard library.
"""
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

here = Path(__file__).resolve().parent
SCRIPTS = ("ordinary_check.py", "ordinary_independent.py",
           "cubic_check.py", "cubic_independent.py", "stress.py")


def run(*argv, error=None):
    obj = subprocess.run([sys.executable, "-B", *argv], cwd=here, capture_output=True,
                         text=True, timeout=120)
    if error:
        assert obj.returncode != 0 and error in obj.stderr, (argv, obj.stderr[-400:])
    else:
        assert obj.returncode == 0, (argv, obj.stderr[-400:])
    return obj.stdout


def ordinary_screens():
    """Integer estimates behind (8), (16) and (17) in Sections 3, 4 and 6, and Theorem 1."""
    # Cube line p=9, b=8 and equal-ranks line p=11, b=9: correction terms of (8).
    for k in list(range(2, 400)) + [10**6, 2**80]:
        for p, b, cube in ((9, 8, True), (11, 9, False)):
            h, g = k, k**(p - 2)
            n = g * h * h
            t, w, N = n * g, k**b, n * n
            a = n if cube else k * n
            assert n == k**p and N == t * h * h
            assert (n + a) * w + 2 * t * h <= 4 * N // k
        # Theorem 1: the partner exceeds the support threshold d <= k^9.
        N, w = k**18, k**8
        # Equality holds at k=2, so the strict inequality needs k >= 3.
        assert (N - N // k) > k**9 * w if k >= 3 else (N - N // k) == k**9 * w
    # Seven-vertex graph exponent against t = k^(2p-2): 49*lambda/12 < 2p-2.
    for p, lam in ((9, Q(391, 100)), (11, Q(489, 100))):
        assert Q(49, 12) * lam < 2 * p - 2
        assert 1200 * Q(49, 12) * lam in (19159, 23961)
    # Price comparison (16), exact squares as printed in the proof of Lemma 14.
    assert Q(1173, 100)**2 + 8**2 > (19 + Q(2955, 100) / 2000 - Q(491, 100))**2
    assert Q(1467, 100)**2 + 9**2 > (23 + Q(3545, 100) / 2000 - Q(589, 100))**2
    # Excluded case: with a single site per party (no 1+lambda legs) the cut fails.
    for p, b, lam in ((9, 8, Q(391, 100)), (11, 9, Q(489, 100))):
        x, y = 3 * lam, Q(b)
        assert x * x + y * y < (2 * p + 1)**2


def posted_parameters():
    """Correction exponent for the parameters of the posted construction (Section 1).

    h=k^500, t=h^2, N=t^2, w=t/k^2. A cube input of side t costs at most
    N/k + t*w + t*w + 2*t*h beyond R(Y); all exponents of k are checked exactly.
    """
    for k in (3, 10, 1000):
        h = k**500
        t, N, w = h * h, h**4, h * h // k**2
        extra = N // k + 2 * t * w + 2 * t * h
        assert extra <= 2 * k**1999 and extra > k**1999
        assert t == k**1000


def lean_parameters():
    """Correction exponent for the parameters of Xie's Lean proof (Section 1).

    n=k^41 values of j, t=n*g=k^80 blocks (j,s) with h=k internal coordinates,
    so t*h=k^81 (k^40 labels (s,alpha) for each j); N=k^82 shared terms, w=k^39.
    A cube input of side n costs at most N/k + n*w + n*w + 2*t*h beyond
    R(Y) >= N - N/k, and d(Y) >= (N - N/k)/w exceeds k^41.
    """
    for k in (2, 3, 10, 10**8):
        N, w = k**82, k**39
        extra = N // k + 2 * k**41 * w + 2 * k**41 * k**40
        assert extra == 3 * k**81 + 2 * k**80
        assert k**81 < extra <= 4 * k**81
        assert (N - N // k) > k**41 * w
        assert 81 * 9 > 17 * 41  # 81/41 > 17/9


def cubic_screens():
    """Closed integer intervals at fixed k for Section 7 (Theorems 4 and 5)."""
    for k in [10**5, 10**7, 10**25, *range(10**5, 10**5 + 512)]:
        n = k**11
        N = n * n
        L = k**21
        lo = 21 * n
        hi = 21 * (k + 1)**11 - 1
        assert hi - n <= k * n and lo - n == 20 * n
        assert hi * hi * 20 <= 1400 * (7 * N - 80 * n - 440 * L)
        for a in [lo - n, hi - n, k * n]:
            w = k**9
            assert a + n <= 2 * k**12
            assert a + n < (N - L) // w
            assert n + 4 * (a * w + 2 * L + n * w + w * w) <= 21 * L
            assert 10 * L + 4 * w * w <= 14 * L
        for v in ((k - 2)**22 + 1, (k - 1)**22):
            assert 5 * L <= N - v <= 44 * L
            assert 2 * N + 21 * L + N + 14 * L - v <= 2 * N - 17 * L + 96 * L
    # The limiting coefficient 7/(20*21^2)=1/1260 exceeds 1/1400, which leaves slack for the ceilings.
    assert Q(7, 20) / 21**2 == Q(1, 1260) and Q(1, 1260) > Q(1, 1400)


MUTANTS = [
    ("ordinary_check.py", 'vertex = "AAABBBD"', 'vertex = "AAAABBD"'),
    ("ordinary_check.py", "Q(391,100)", "Q(393,100)"),
    ("ordinary_check.py", "data[x,V,z]-=1", "data[x,V,z]-=0"),
    ("ordinary_independent.py", "1<<(8+c)", "1<<8"),
    ("ordinary_independent.py", "u[l] += right[i]+V", "u[l] += right[i]"),
    ("ordinary_independent.py", "3*L <= N-e <= 48*L", "3*L <= N-e <= 43*L"),
    ("cubic_check.py", "xyz(acc,-2,B,B,B)", "xyz(acc,-1,B,B,B)"),
    ("cubic_check.py", "d==2*b-1", "d==2*b"),
    ("cubic_independent.py", "if a*b*c==1", "if a*b*c==-1"),
    ("cubic_independent.py", "uc[ix]+=2*f+t", "uc[ix]+=2*f"),
    ("cubic_independent.py", "else Fraction(pivots[0][i],pivots[0][j])", "else Fraction(0)"),
    ("cubic_independent.py", "b*(b+1)//2", "b*(b-1)//2"),
    ("cubic_independent.py", "3*t+b", "3*t-b"),
]


def main():
    ordinary_screens()
    posted_parameters()
    lean_parameters()
    cubic_screens()
    for name in SCRIPTS:
        run("-O", name, error="Verification requires assertions")
    run("ordinary_check.py", "--base")
    run("cubic_check.py", "--base")
    rejected = 0
    for name in ("ordinary_check.py", "cubic_check.py"):
        run(name, "--mutate", error="AssertionError")
        rejected += 1
    with TemporaryDirectory() as temp:
        target = Path(temp) / "altered.py"
        for name, before, after in MUTANTS:
            src = (here / name).read_text()
            assert before != after and src.count(before) == 1, (name, before)
            target.write_text(src.replace(before, after))
            run(str(target), error="AssertionError")
            rejected += 1
    assert rejected == 15
    print(f"Integer screens passed. Rejected {rejected} mutations and checked 5 optimized-mode refusals.")


if __name__ == "__main__":
    main()
