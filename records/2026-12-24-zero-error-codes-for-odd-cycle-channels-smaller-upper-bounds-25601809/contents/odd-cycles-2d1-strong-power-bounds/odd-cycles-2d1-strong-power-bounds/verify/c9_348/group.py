"""Automorphisms of C_9^3 used here: p -> M p + t with M a signed permutation matrix (coordinate permutation and negations),
t a translation. (Each is a graph automorphism: it preserves coordinatewise cyclic distance.) Order 48*729."""
import itertools, c9lib as L
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
P3 = L.pts(3)
def maps():
    for perm in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            for t in itertools.product(range(9), repeat=3):
                yield (perm, sg, t)
def apply(g, p):
    perm, sg, t = g
    return tuple((sg[a] * p[perm[a]] + t[a]) % 9 for a in range(3))
def img(g, S):
    return frozenset(apply(g, p) for p in S)
