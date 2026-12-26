#!/usr/bin/env python3
"""Positive control: the same ball and clauses, but the exact point degrees are replaced by 'at most deg' and exactly NL further lines are asked
for.  A model must decode to a bipartite graph with girth >= 8 (own BFS).  NL = 19 is the real question (all degrees exact)."""
import sys, itertools, subprocess, os, enc
from pysat.card import CardEnc, EncType
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); from validate import girth_ok
W = os.environ['WORK']; B = os.path.dirname(os.path.abspath(__file__)) + '/../../../f42-work/bin/cadical'
def solve(low, NL, sb):
    real = enc.CardEnc.equals; enc.CardEnc.equals = staticmethod(lambda **k: CardEnc.atmost(**k))
    try: top, cl = enc.build(low, sb)
    finally: enc.CardEnc.equals = real
    base = 253; tv = [base + 1 + i for i, t in enumerate(itertools.combinations(range(23), 3)) if t[1] >= 4 and not (t[0] < 4)]
    c = CardEnc.equals(lits=tv, bound=NL, top_id=top, encoding=EncType.totalizer); cl += c.clauses; f = W + '/ctl%d.cnf' % NL; enc.write(f, max(top, c.nv), cl)
    r = subprocess.run([B, '-q', '-t', '60', f], capture_output=True, text=True)
    if r.returncode != 10: return {20: 'UNSAT', 0: 'TO'}[r.returncode]
    val = {int(x) for l in r.stdout.splitlines() if l[0] == 'v' for x in l[1:].split()}
    lines = [(0, 1, 2, 3)] + [t for i, t in enumerate(itertools.combinations(range(23), 3)) if base + 1 + i in val and not t[2] < 4]
    e = sum(map(len, lines)); assert girth_ok(23, lines) and len(lines) == 9 + NL and e == 28 + 3 * NL; return 'SAT, girth>=8 ok, %d x %d, %d edges' % (23, len(lines), e)
if __name__ == '__main__':
    for NL in map(int, sys.argv[1:]):
        for low in enc.orbits()[:3]: print(NL, low, 'sb', solve(low, NL, True), '| nosb', solve(low, NL, False), flush=True)
