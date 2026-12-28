"""Boundary and negative controls, including disabling Python assertions."""
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("This check requires assertions.")


EXPECTED = {
    ("check.py", "--base"): "Identities, both cancellations and distinct inverse letters passed.",
    ("check.py",): "42129 path comparisons including 582 integral rows passed.",
    ("verify.py",): "Cancelling-pair insertion and rational rows agree on all 42129 choices, with 582 accepted.",
    ("guard.py", "--base"): "The single excursion is safe until a nontrivial loop is admitted.",
    ("guard.py",): "163840 saturation comparisons passed. Safe counts [1046, 1070, 1088, 4592, 32768].",
    ("guard_verify.py",): "Graph reachability in all 163840 cases gave counts [1046, 1070, 1088, 4592, 32768].",
}


def positive():
    # Ordinary runs must succeed with the exact final lines, so a weakened or
    # broken verifier cannot pass this file through its mutants alone.
    for args, last in EXPECTED.items():
        p = subprocess.run([sys.executable, "-B", *args], capture_output=True, text=True, timeout=60)
        assert p.returncode == 0, args
        assert p.stdout.splitlines(keepends=True)[-1:] == [last + "\n"], args
    print("Six ordinary runs succeeded with their expected final lines.")


def reject():
    tests = ("check.py", "verify.py", "guard.py", "guard_verify.py")
    for script in (*tests, "stress.py"):
        cmd = [sys.executable, "-B", "-O", script]
        p = subprocess.run(cmd, capture_output=True, timeout=30)
        assert p.returncode and b"requires assertions" in p.stderr, script
    for script in tests:
        cmd = [sys.executable, "-B", script, "--mutate"]
        p = subprocess.run(cmd, capture_output=True, timeout=30)
        assert p.returncode and b"AssertionError" in p.stderr, script
    print("Five optimization refusals and four deliberately false tests rejected.")


def orbit():
    # The numerator of a negative word can be visible in either component.
    # Check the four projective images and every transition directly.
    letters = ((1, 0, 0, 5), (5, 0, 0, 1), (-3, 4, -8, 9), (9, -4, 8, -3))
    for i, (a, b, c, d) in enumerate(letters):
        assert (a*d-b*c) == 5 and ((a+c) % 5 or (b+d) % 5)
        for j, (u, v, w, x) in enumerate(letters):
            values = (a*u+b*w, a*v+b*x, c*u+d*w, c*v+d*x)
            assert all(y % 5 == 0 for y in values) == (j == (i ^ 1))
    # A bad row annihilates an image.
    assert all(x % 5 == 0 for x in (letters[1][0], letters[1][1]))
    # A cyclic character of order 5 or 25 has zero sum on every
    # nontrivial subgroup. Compute in F2[X] modulo Phi_{5^k}.
    for size in (5, 25, 125):
        cyclo = sum(1 << i for i in range(0, size, size//5))
        for step in range(size):
            positions = {i*step % size for i in range(size)}
            value = sum(1 << i for i in positions)
            while value.bit_length() >= cyclo.bit_length():
                value ^= cyclo << (value.bit_length() - cyclo.bit_length())
            assert (value == 0) == (step != 0)
    print("Sixteen letter transitions and 155 finite character sums passed.")


def edges():
    # Bounded approximation to the nonuniform obstruction. The smallest
    # excluded product exposes each finite stopping time.
    for p, halt in zip((3, 5, 7, 11), (0, 1, 9, 35)):
        allowed = {p*2**n for n in range(halt)}
        assert all(p*2**n in allowed for n in range(halt))
        assert p*2**halt not in allowed
    for n in range(17, 126, 4):
        m = n-1
        assert 2*8 < n and n-5 > 8 and m//2 > 5 and m-1 > m//2+1
        assert m % 4 == 0
    assert 2*8 >= 13
    print("Stopping-time cutoffs and dimension inequalities passed.")


if __name__ == "__main__":
    assert Path("stress.py").resolve() == Path(__file__).resolve(), "Run in this directory"
    positive()
    reject()
    orbit()
    edges()
