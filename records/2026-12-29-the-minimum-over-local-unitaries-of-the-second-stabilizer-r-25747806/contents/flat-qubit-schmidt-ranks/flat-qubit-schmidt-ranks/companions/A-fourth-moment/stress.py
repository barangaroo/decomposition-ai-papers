"""Run corrupted coefficient checks and verify that every entry point needs assertions."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import subprocess
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")

HERE = Path(__file__).resolve().parent
PROGRAMS = ['split', 'algebra', 'blocks', 'operators', 'stability', 'contrast', 'stress']


def rejected(program, reason=None):
    mode = ['-O'] if reason is None else []
    tail = [] if reason is None else ['--mutate']
    p = subprocess.run([sys.executable, '-B']+mode+[program+'.py']+tail,
                       capture_output=True, text=True, cwd=HERE, timeout=20)
    assert p.returncode and p.stderr
    if reason is not None:
        assert 'AssertionError' in p.stderr and reason in p.stderr
    else:
        assert 'Traceback' not in p.stderr


def real_arguments():
    # Independent weighted counts by translation intersections.
    def count(k):
        weights = [min(4, max(0, k-4*i)) for i in range(16)]
        return sum(sum(w*weights[j^x] for j, w in enumerate(weights))**2 for x in range(16))

    g = [count(i) for i in range(65)]
    for i, v in enumerate(g):
        assert 16*(v-g[64-i]) == i**4 - (64-i)**4
        assert all(v >= g[j]+g[i-j] for j in range(i+1))
        if i < 4:
            assert v == i**4
        else:
            a = 1 << (i.bit_length()-1)
            assert v == 4*a**3 + 24*a*(i-a)**2 + g[i-a]
    assert g[6] != 2**3*g[3]  # Fractional entries do not obey integer dilation.
    # The coefficient at t^4 must not be discarded on a near-flat orbit.
    assert Q(1, 6)-16*Q(1, 5000) >= Q(1, 10)
    assert Q(1,7000)+608*Q(1,7000)**2 < Q(1,5000)
    assert 4*608+7000 < 10000
    print('All quarter-grid sums, complements, non-dilation and threshold constants checked')


if __name__ == '__main__':
    real_arguments()
    for entry, message in [('split', 'off-diagonal coefficient'), ('algebra', 'AssertionError'),
                           ('stability', 'prefix count'), ('contrast', 'plane multiplicity')]:
        rejected(entry, message)
    for entry in PROGRAMS:
        rejected(entry)
    print('Four corruptions and seven optimized runs rejected')
