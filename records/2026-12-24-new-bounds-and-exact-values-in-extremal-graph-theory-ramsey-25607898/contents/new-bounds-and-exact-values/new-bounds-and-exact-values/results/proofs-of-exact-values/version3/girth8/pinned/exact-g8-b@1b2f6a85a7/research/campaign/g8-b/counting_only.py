#!/usr/bin/env python3
"""Re-runnable, SAT-free check of the cells whose degree-sequence pairs are all excluded by F1-F3 (see FILTERS.md).
Self-contained on purpose: it does not import pairs.py.  Each line gives a candidate (D,R) and one violated inequality."""
import itertools
CELLS = [  # rows m, columns n, e, U(m,n-1), U(m-1,n)
    (23, 31, 93, 90, 89), (24, 32, 97, 94, 93), (24, 33, 99, 96, 95)]
def seqs(n, e, lo):
    def go(k, left, top):
        if k == 0:
            if left == 0: yield ()
            return
        for d in range(min(top, left - lo * (k - 1)), lo - 1, -1):
            for r in go(k - 1, left - d, d): yield (d,) + r
    return go(n, e, e)
ok = True
for m, n, e, Uc, Ur in CELLS:
    cm, rm = e - Uc, e - Ur; print('(%d,%d) e=%d: assumes ex(%d,%d)<=%d, ex(%d,%d)<=%d; column degrees >= %d, row degrees >= %d' % (m, n, e, m, n - 1, Uc, m - 1, n, Ur, cm, rm))
    for D, R in itertools.product(seqs(n, e, cm), seqs(m, e, rm)):
        why = None
        for A, B, side in ((R, D, 'row'), (D, R, 'column')):
            for r in sorted(set(A)):
                s = sum(d - 1 for d in sorted(B)[:r]); lhs = s * (min(A) - 1); rhs = len(B) - r
                if lhs > rhs: why = 'a %s of degree %d meets >= %d others, each with >= %d further neighbours: %d > %d' % (side, r, s, min(A) - 1, lhs, rhs)
        print('   D max %d, R = %s: %s' % (D[0], ' '.join('%dx%d' % (d, R.count(d)) for d in sorted(set(R), reverse=True)), why or 'NOT EXCLUDED')); ok &= why is not None
print('ALL EXCLUDED' if ok else 'FAILED')
