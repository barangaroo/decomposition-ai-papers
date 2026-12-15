"""Recompute both covers and agree on every exponent count."""
if not __debug__:
    raise SystemExit('Assertions required')
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIMES = (3,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,
          73,79,83,89,97,101,103,107,109,113)


def check(first, second):
    assert tuple(sorted(first)) == PRIMES
    assert set(second) == set(range(16))
    assert all(set(p) == set(PRIMES) for p in second.values())
    for q in PRIMES:
        cap = (5*q**4-1)//81
        assert first[q] == (q,(cap-1)//10,0)
        # Offset j starts at 11+10*j, then advances by 160.
        for j, row in second.items():
            assert row[q] == (cap+149-10*j)//160
        assert sum(row[q] for row in second.values()) == first[q][1]
    assert sum(row[1] for row in first.values()) == 6250352


def run():
    with TemporaryDirectory() as temp:
        stage = Path(temp)
        for task in ('phase','offaxis','direct'):
            subprocess.run([sys.executable,HERE/(task+'.py'),stage],check=True)
        assert len(list(stage.iterdir())) == 44
        first = {q:tuple(map(int,(stage/f'q{q}.txt').read_text().split())) for q in PRIMES}
        second = {}
        for j in range(16):
            rows = (stage/f'job{j}.txt').read_text().splitlines()
            assert len(rows) == len(PRIMES)
            second[j] = dict(tuple(map(int,row.split())) for row in rows)
        check(first,second)
    print('S3 both exclusions agree on all 28 exponents and 6250352 candidates')


if __name__=='__main__':
    run()
