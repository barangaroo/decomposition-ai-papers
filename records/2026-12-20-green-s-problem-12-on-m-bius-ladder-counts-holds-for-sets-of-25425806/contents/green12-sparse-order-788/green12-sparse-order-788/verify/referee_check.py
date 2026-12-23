"""Run ref_check.py (an independent exact checker written by the referee: Sturm sequences over Fractions, no
Bernstein bisection, its own derivation of the polynomials) on every N from 279 to 788.

ref_check.check_pair raises ref_check.Fail on any defect; ref_check.ymin rejects modes other than 'gen' and 'int'.
This driver also asserts the same pair list as author_check.py and that the 'int' pairs are exactly (780..788, 82).
Usage: python3 referee_check.py [JOBS]
"""
import os, sys, json
from concurrent.futures import ProcessPoolExecutor

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import ref_check as rc

CERTS = os.path.join(HERE, '..', 'certs')
LO, HI = 279, 788


def one(N):
    data = json.load(open(os.path.join(CERTS, f'N{N}.json')))
    need = rc.required(N)
    assert sorted(int(k) for k in data) == need, f'pair list mismatch at N={N}'
    pieces = 0
    for m in need:
        pieces += rc.check_pair(N, m, data[str(m)])       # raises rc.Fail if anything is wrong
    ints = [m for m in need if data[str(m)]['mode'] == 'int']
    return N, len(need), pieces, ints


if __name__ == '__main__':
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else max(1, (os.cpu_count() or 2) - 2)
    with ProcessPoolExecutor(jobs) as ex:
        res = sorted(ex.map(one, sorted(range(LO, HI + 1), reverse=True), chunksize=1))
    assert [r[0] for r in res] == list(range(LO, HI + 1))
    ints = [(N, m) for N, _, _, im in res for m in im]
    assert ints == [(N, 82) for N in range(780, 789)], ints
    pairs, pieces = sum(r[1] for r in res), sum(r[2] for r in res)
    print(f'referee check: all {pairs} pairs for {LO} <= N <= {HI} certified, {pieces} y-pieces checked')
