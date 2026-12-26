"""Referee U: brute-force canonical forms (all y! renamings), independent of confU.  set Y before use via setup(y)."""
import itertools
import numpy as np
G = {}
def setup(y):
    if G.get('y') == y: return
    P = np.array(list(itertools.permutations(range(y))), dtype=np.int64); T = np.zeros((len(P), 1 << y), dtype=np.int64)
    for l in range(y): T |= (((np.arange(1 << y) >> l) & 1)[None, :]) << P[:, l][:, None]
    G.update(y=y, P=P, T=T)
def canon(P):
    PE, TA = G['P'], G['T']
    if not P: return (), np.arange(len(PE))
    im = np.sort(TA[:, list(P)], axis=1); o = np.lexsort(im[:, ::-1].T); best = im[o[0]]
    return tuple(int(x) for x in best), np.nonzero(np.all(im == best, axis=1))[0]
def ckey(P, r, lab, other):
    """canonical form of a case: pattern P (member bitmasks), root r, lab = (member mask, degree) for members through r, other = degrees of the other root points"""
    PE, TA = G['P'], G['T']; cP, idx = canon(P); best = None
    for k in idx:
        key = (int(PE[k][r]), tuple(sorted((int(TA[k][m]), d) for m, d in lab)), tuple(sorted(other)))
        if best is None or key < best: best = key
    return (cP,) + best
