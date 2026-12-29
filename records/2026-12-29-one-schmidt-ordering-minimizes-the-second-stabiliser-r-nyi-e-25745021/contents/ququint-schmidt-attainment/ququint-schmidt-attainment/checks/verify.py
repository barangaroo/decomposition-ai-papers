#!/usr/bin/env python3
"""Check every identity of the two-ququint certificate with integer arithmetic."""
import argparse
import os

if not __debug__:
    raise SystemExit('Exact verification requires assertions. Run without -O.')
for key in ('VECLIB_MAXIMUM_THREADS', 'OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS',
            'MKL_NUM_THREADS'):
    os.environ[key] = '1'

import ordering
import weyl


def base():
    # Unnormalized amplitudes 2,1 on coordinates 0,1. The shift-zero
    # energy is the squared autocorrelation norm of (4,1,0,0,0).
    a = (2, 1, 0, 0, 0)
    score = 0
    for d in range(5):
        b = [a[i]*a[(i+d) % 5] for i in range(5)]
        score += sum(sum(b[i]*b[(i+t) % 5] for i in range(5))**2 for t in range(5))
    gaps = [1, 1, 0, 0, 0]
    diagonal = sum(weight for mon, weight in ordering.aligned().items()
                   if all(gaps[i] for i in mon))
    assert score == diagonal == 353
    assert ordering.verify() == 396
    ordering.maximum()
    ordering.ties()
    print('BASE PASS. Rank-two purity 353/625 and all spectral comparisons.')


def verify():
    assert ordering.verify() == 396
    ordering.maximum()
    ordering.ties()
    print('Ordering checked at all 495 monomials and ties on all 32 gap patterns.', flush=True)
    import projection
    import squares
    reps, _, sizes = weyl.orbits()
    wedge, d = projection.contribution()
    print('Hermitian projection of rank 360 and third minors checked.', flush=True)
    grams, g = squares.contribution()
    print('All six Gram lower bounds and expansions checked.', flush=True)
    assert len(reps) == len(grams) == len(wedge) == len(sizes) == 2045
    assert g % d == 0
    for i, m in enumerate(reps):
        left = weyl.scale(weyl.target(m), sizes[i]*g)
        right = weyl.plus(weyl.scale(grams[i], 12000), weyl.scale(wedge[i], 600*(g//d)))
        assert left == right, ('Coefficient mismatch', m, left, right)
    print('PASS. Exact coefficient identity in 2045 orbits of 420732 neutral monomials.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    grp = parser.add_mutually_exclusive_group()
    grp.add_argument('--mutate', action='store_true')
    grp.add_argument('--base', action='store_true')
    args = parser.parse_args()
    if args.base:
        base()
    elif args.mutate:
        ordering.verify(mutate=True)
    else:
        verify()
