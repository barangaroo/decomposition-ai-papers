"""Lemma 4 for straight lines: build the 2m lines with 90-digit decimal arithmetic (standard library),
phi0 = pi/(3.7 m), eps = 1e-4/m^2, delta = 1e-8/m^4, compute every crossing, sort the crossings along each
line in its direction e(theta + pi/2), and assert the order is exactly the order of Lemma 4. Also asserts that
all slopes are distinct and reports the smallest gap between consecutive crossings along a line.
m = 3, 9, 15, 21, 27, 33 by default."""
import sys
from decimal import Decimal as D, getcontext
from common import lemma1_sequences
getcontext().prec = 90


def pi():
    getcontext().prec += 5
    # Machin: pi = 16 atan(1/5) - 4 atan(1/239)
    def atan_inv(x):
        x = D(x); s = t = D(1) / x; x2 = x * x; k = 1; sign = -1
        while True:
            t /= x2; term = t / (2 * k + 1)
            if term == 0: break
            s += sign * term; sign = -sign; k += 1
        return s
    r = 16 * atan_inv(5) - 4 * atan_inv(239)
    getcontext().prec -= 5
    return +r


PI = pi()


def cos_sin(x):
    x = x % (2 * PI)
    getcontext().prec += 5
    c = s = D(0); term = D(1); k = 0
    while True:
        if k % 2 == 0: c += term if (k // 2) % 2 == 0 else -term
        else: s += term if (k // 2) % 2 == 0 else -term
        k += 1; term = term * x / k
        if abs(term) < D(10) ** (-(getcontext().prec + 2)): break
    getcontext().prec -= 5
    return +c, +s


def lines(m, flip=None):
    phi0 = PI / (D("3.7") * m); eps = D("1e-4") / m ** 2; dlt = D("1e-8") / m ** 4
    L = {}
    for k in range(m):
        th = 2 * PI * k / m + phi0
        c, s = cos_sin(th); L[(k, 0)] = (c, s, 1 + eps, th)
        tw = th + dlt if flip == k else th - dlt
        c, s = cos_sin(tw); L[(k, 1)] = (c, s, 1 - eps, tw)
    return L


def sequences(L):
    """crossing partners along each line, sorted along the line's own direction."""
    out = {}
    for a in L:
        ca, sa, ra, _ = L[a]; par = []
        for b in L:
            if b == a: continue
            cb, sb, rb, _ = L[b]
            det = ca * sb - cb * sa
            assert abs(det) > D("1e-40"), "parallel lines"
            x = (ra * sb - rb * sa) / det; y = (ca * rb - cb * ra) / det
            par.append((-x * sa + y * ca, b))
        par.sort(); out[a] = par
    return out


def run(m):
    q = (m - 1) // 2
    L = lines(m)
    keys = list(L)
    def lab(a, b):
        (k1, s1), (k2, s2) = a, b
        if k1 == k2: return ('T', k1)
        d = (k2 - k1) % m
        return ('X', k1, d, s1, s2) if d <= q else ('X', k2, m - d, s2, s1)
    seqs = lemma1_sequences(m); mingap = None
    for a in keys:
        ca, sa, ra, _ = L[a]
        par = []
        for b in keys:
            if b == a: continue
            cb, sb, rb, _ = L[b]
            det = ca * sb - cb * sa
            assert abs(det) > D("1e-40"), "parallel lines"
            x = (ra * sb - rb * sa) / det; y = (ca * rb - cb * ra) / det
            v = -x * sa + y * ca          # coordinate along e(theta_a + pi/2)
            par.append((v, lab(a, b)))
        par.sort()
        for (v1, _), (v2, _) in zip(par, par[1:]):
            g = v2 - v1
            assert g > 0
            mingap = g if mingap is None or g < mingap else mingap
        assert [l for _, l in par] == seqs[a], ("order differs from Lemma 4", m, a)
    return mingap


def flipped_obstruction(m=9, k=0):
    """Reverse the turn of the single twin line L_k^1. Return a degree-4 crossing whose four neighbours split
    into two adjacent pairs, each pair forming a triangle with it: in a proper 3-colouring each of the two
    colours other than its own then appears exactly twice around it, so no odd 3-colouring exists."""
    seq = sequences(lines(m, flip=k))
    for par in seq.values():
        for (v1, _), (v2, _) in zip(par, par[1:]):
            assert v2 > v1, "flipped arrangement not simple"
    adj = {}
    for a, par in seq.items():
        names = [frozenset((a, b)) for _, b in par]
        for u, v in zip(names, names[1:]):
            adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    for v, nb in adj.items():
        if len(nb) != 4: continue
        nb = list(nb)
        for a, b in [(0, 1), (0, 2), (0, 3)]:
            rest = [i for i in range(4) if i not in (a, b)]
            if nb[b] in adj[nb[a]] and nb[rest[1]] in adj[nb[rest[0]]]:
                return sorted(v)
    return None


ms = [int(x) for x in sys.argv[1:]] or [3, 9, 15, 21, 27, 33]
obst = flipped_obstruction()
assert obst == [(0, 0), (5, 0)], ("expected two triangles at the crossing of L_0^0 and L_5^0", obst)
gaps = {m: run(m) for m in ms}
print("GEOMETRY OK: the straight lines realize the order of Lemma 4 for m = " + ", ".join(map(str, ms))
      + "; smallest gap between consecutive crossings " + "%.2e" % float(min(gaps.values()))
      + "; with the turn of L_0^1 reversed (m = 9) the crossing of L_0^0 and L_5^0 lies on two triangles")
