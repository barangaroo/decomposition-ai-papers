"""Mutant controls, assertion enforcement, support and phase tests."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from hashlib import sha256
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O.")

ROOT = Path(__file__).resolve().parent
CASES = {'cover': 'insufficient cover', 'incidence': 'large-block margin',
         'plateau': 'failed block certificate', 'polynomial': 'expanded polynomial',
         'frames': 'ordered cube value', 'cubes': 'rank seventeen'}


def phase_space():
    # A Walsh transform over syndrome shifts must be strict when two diagonal blocks occur.
    for v in product(range(4), repeat=4):
        avg = F(sum(sum(x*(-1)**((j & i).bit_count()) for i, x in enumerate(v))**4
                    for j in range(4)), 4)
        lower = sum(x**4 for x in v)
        assert avg >= lower and (avg == lower) == (sum(x != 0 for x in v) <= 1)
    # A nonempty prefix spans its minimal binary subspace by differences.
    for k in range(1, 130):
        assert {i ^ j for i, j in product(range(k), repeat=2)} == set(range(1 << (k-1).bit_length()))
    # Three-way separation of the powers supporting 529. Four bit positions are insufficient in general.
    assert 16*(16+1) > 256 and 16*(16+1) <= 512
    # The discarded trace may grow with dimension. Use contractivity for its second moment.
    for j in (4, 16, 28, 40, 52, 64):
        a = 1 << j
        r, l = 17*a//16, F(a, 1408)
        assert l <= r and 4*r*l <= (2*r)**2
        assert 6*r*l**2+4*r*l**2+l**3 <= 11*r*l**2
        if j >= 28:
            assert l*l > r
    a = 2**25
    l = 8192
    r = a*17//16
    assert l <= a//1408 and F(l*l, r) == F(32, 17)
    assert l**4 > r*l*l and l**3 < r*l*l
    print("Scaling of the discarded trace checked through a leading block of size 2^64")
    # At the upper-size endpoint two flat examples and one-step attenuation.
    for k in range(1, 1025):
        a = 1 << (40_000_000*k**4-1).bit_length()
        assert k*16 <= a and 1_280_000*k**4 < 14*a
        assert 4*10**7*k**4 <= a
    print("256 syndrome tests, 129 prefix supports and 1024 two-sided thresholds checked")


def negative():
    for program, phrase in CASES.items():
        run = subprocess.run([sys.executable, '-B', program+'.py', '--mutate'],
                             cwd=ROOT, text=True, capture_output=True, timeout=30)
        assert run.returncode and 'AssertionError' in run.stderr and phrase in run.stderr, program
    for program in [*CASES, 'stress']:
        run = subprocess.run([sys.executable, '-B', '-O', program+'.py'],
                             cwd=ROOT, text=True, capture_output=True, timeout=30)
        assert run.returncode and run.stderr and 'Traceback' not in run.stderr
    print("Six mutations and seven optimized runs rejected")


if __name__ == '__main__':
    assert sha256((ROOT/'sources'/'Pauli-moments.md').read_bytes()).hexdigest() == (
        'b45e268e2c5da0122e37a6e7de0ded325310536043525961c7cc50c21a71a9b0')
    phase_space()
    negative()
