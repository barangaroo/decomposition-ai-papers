"""Cross-check every finite case, plus explicit mutations and boundaries."""
if not __debug__:
    raise SystemExit('Verification requires assertions')
import copy
from itertools import combinations
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True
import check as cubical
import independent as nerve


def check_records():
    total = 0
    for probes, mask, b, raised in cubical.records():
        args = [mask & 1, mask >> 1, [(probes >> i)&1 for i in range(3)]]
        for m, expected in enumerate([b]+raised):
            actual = nerve.scores(*args, m)
            assert expected == actual, (probes, mask, m, expected, actual)
            total += 1
    # A projection of only the switched grain. Verify every admissible pixel subset
    # on the horizontal line through its centre, and find a separating two-pixel test.
    g = cubical.G
    a, b, c, d = g['base']
    end1, j, q, l = g['left']
    r, j2, end2, l2 = g['right']
    assert q == a and r == c and j == b == j2 and l == d == l2
    def census(points, par):
        ans = []
        for s in range(4):
            if cubical.parity(s) == par:
                lo = end1 if s & 1 else a
                hi = end2 if s & 2 else c
                ans.append(tuple(lo <= x <= hi for x in points))
        return sorted(ans)
    sites = range(end1, end2+1)
    bound = int(cubical.V['RANGE'])
    for n in range(1, bound+2):
        for pts in combinations(sites, n):
            if pts[-1]-pts[0] <= bound:
                assert census(pts,0) == census(pts,1)
    assert census([end1,end2],0) != census([end1,end2],1)
    # Move the bridge above both end pieces to break the sign witness.
    changed = copy.deepcopy(g)
    changed['probes'][1][1] += 3
    changed['probes'][1][3] += 3
    assert sum((-1)**cubical.parity(s)*nerve.scores(s&1,s>>1,[1]*3,desc=changed)[0]
               for s in range(4)) == 0
    # A boundary point counts as an intersection for these closed crops.
    assert cubical.betti([[0,0,1,1],[1,1,2,2]]) == (1,0,0)
    assert cubical.betti([[0,0,1,1],[2,1,3,2]]) == (2,0,0)
    assert cubical.betti([]) == (0,0,0)
    assert cubical.betti([g['base']]*2) == (1,0,0)
    assert cubical.mask_test(1) == 1
    # Omission of the order-zero rank correction gives the wrong answer.
    assert nerve.scores(0,0,[0]*3,2)[1] != nerve.scores(0,0,[0]*3)[0]
    print('paired ranks', total, 'including base cases')
    print('distinguishing wider test, disconnected bridge, coincident and empty pieces checked')


def refusal():
    for name in ('check.py','independent.py','stress.py'):
        test = subprocess.run([sys.executable,'-O',str(Path(__file__).with_name(name))],
                              capture_output=True,text=True,timeout=30)
        assert test.returncode and 'Verification requires assertions' in test.stderr
    print('all three refuse -O')


if __name__ == '__main__':
    check_records()
    refusal()
