#!/usr/bin/env python3
"""Clean-room gate check of gold7.json (written without reading certificate.py / orbits.py /
truth_orbits.py).  Pure integer arithmetic, stdlib only.

Checks
 1. Field F_2[z]/(z^7+z+1) (modulus 131); beta = 9 = z^3+1 generates a normal basis.
 2. Both circuits in gold7.json (11 and 14 ANDs, one AND layer, XOR free) evaluate to x^5 on all
    128 inputs, with x and x^5 written in the normal basis (coordinate i <-> beta^(2^i)).
    Tries the natural conventions and reports which one matches (must be unique / natural).
 3. The 14-gate circuit is literally rotation-equivariant (gates closed under cyclic shift of
    input masks, output masks shift consistently).
 4. x^5 is almost bent on F_2^7: Walsh values in {0, +-16} for every nonzero component;
    every component has polar (alternating-form) rank 6.
 5. Lower bound arithmetic: no binary linear [r,7,>=3] code for r<=10 (Hamming bound), and an
    exhaustive check that no [10,7,3] binary code exists (independent of the Hamming bound).
 6. No 2-dim covector subspace of F_2^7 is invariant under the cyclic shift (orbit size 7).
 7. Routing counts for the Cayley set S={(x,x^5)}: each of the 16,256 outside targets is the sum
    of exactly 21 unordered triples of distinct points of S; 8,001 of them are sums of two
    distinct nonzero points (cut 3*21-1=62), 8,255 are not (cut 63).
 8. Independent recount of Frobenius orbit pairs of 2-planes whose 14 wedges span the 7 component
    polar forms, for x^3, x^5, x^9 (claimed 215, 268, 239).
"""
import json, sys, itertools

import os
PATH = sys.argv[1] if len(sys.argv) > 1 else \
    os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', 'tensor', 'gold7.json')
J = json.load(open(PATH))
MOD = J['field_modulus']; BETA = J['normal_generator']; POW = J['power']
assert MOD == 131 and BETA == 9 and POW == 5
N = 7

def gmul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a & 0x80: a ^= MOD
    return r

def gpow(a, e):
    r = 1
    while e:
        if e & 1: r = gmul(r, a)
        a = gmul(a, a); e >>= 1
    return r

par = lambda v: bin(v).count('1') & 1

# 1. normal basis
nb = [gpow(BETA, 1 << i) for i in range(N)]
span = {0}
for b in nb:
    span |= {s ^ b for s in span}
assert len(span) == 128, 'beta does not generate a normal basis'
coord_of = {}
for m in range(128):
    v = 0
    for i in range(N):
        if m >> i & 1: v ^= nb[i]
    coord_of[v] = m          # field element -> normal-basis coordinate vector
elem_of = {m: v for v, m in coord_of.items()}
F = [coord_of[gpow(elem_of[m], POW)] for m in range(128)]   # x^5 in normal coordinates
print('1. normal basis from beta=9 mod z^7+z+1: OK')

# 2. evaluate circuits
def evalc(circ, x, rev_in=False, rev_out=False):
    gates = circ['gates']; outs = circ['output_masks']; r = len(gates)
    xi = int(format(x, '07b')[::-1], 2) if rev_in else x
    w = 0
    for j, (a, b) in enumerate(gates):
        w |= (par(a & xi) & par(b & xi)) << j
    w |= xi << r
    y = 0
    for i, om in enumerate(outs):
        y |= par(om & w) << i
    return int(format(y, '07b')[::-1], 2) if rev_out else y

for name in ('one_layer', 'frobenius_cyclic'):
    c = J[name]
    assert all(0 <= a < 128 and 0 <= b < 128 for a, b in c['gates'])
    assert all(0 <= om < 1 << (len(c['gates']) + 7) for om in c['output_masks'])
    hits = [(ri, ro) for ri in (False, True) for ro in (False, True)
            if all(evalc(c, x, ri, ro) == F[x] for x in range(128))]
    print(f'2. {name}: {len(c["gates"])} AND gates; conventions matching x^5 on all 128 inputs: {hits}')
    assert (False, False) in hits

# 3. rotation equivariance of the 14-gate circuit
rot7 = lambda m: ((m << 1) | (m >> 6)) & 127
c = J['frobenius_cyclic']; G = [tuple(g) for g in c['gates']]
Gset = {frozenset(g) for g in G}
assert all(frozenset((rot7(a), rot7(b))) in Gset for a, b in G)
perm = [G.index(next(h for h in G if frozenset(h) == frozenset((rot7(a), rot7(b))))) for a, b in G]
def rotw(om):  # rotate a 21-bit output mask: gates by perm, inputs by rot7
    r = 0
    for j in range(14):
        if om >> j & 1: r |= 1 << perm[j]
    return r | (rot7(om >> 14) << 14)
outs = c['output_masks']
assert all(rotw(outs[i]) == outs[(i + 1) % 7] for i in range(7))
assert sorted(len({j, perm[j], perm[perm[j]]}) for j in range(14)) == [3] * 14
print('3. 14-gate circuit: gate set closed under rotation (two 7-cycles), output masks rotate: OK')

# 4. almost bent + polar ranks
def walsh_max(u):
    vals = set()
    for a in range(128):
        s = sum(1 - 2 * (par(u & F[x]) ^ par(a & x)) for x in range(128))
        vals.add(abs(s))
    return vals
allv = set()
for u in range(1, 128):
    allv |= walsh_max(u)
assert allv <= {0, 16}, allv
def polar_rank(u):
    g = lambda x: par(u & F[x])
    rows = []
    for i in range(N):
        r = 0
        for k in range(N):
            # B(e_i,e_k) = g(e_i+e_k)+g(e_i)+g(e_k)+g(0)
            if g((1 << i) ^ (1 << k)) ^ g(1 << i) ^ g(1 << k) ^ g(0): r |= 1 << k
        rows.append(r)
    return gf2rank(rows)
def gf2rank(rows):
    rows = list(rows); rk = 0
    for bit in range(64):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk
assert {polar_rank(u) for u in range(1, 128)} == {6}
print('4. x^5: all 127 components have Walsh |values| in {0,16} (almost bent), polar rank 6: OK')

# 5. code bound
for r in range(7, 11):
    assert 2 ** 7 * (1 + r) > 2 ** r
assert 2 ** 7 * 12 <= 2 ** 11
# exhaustive: a [10,7,3] code exists iff a parity-check 3x10 matrix with distinct nonzero columns
# exists -> needs 10 distinct nonzero vectors in F_2^3 (only 7): impossible.  Brute-force anyway
# over systematic generators [I_7 | P], P a 7x3 matrix: d>=3 needs every row of P weight>=2 and
# rows pairwise distinct (weights of sums of two rows >=1) -- only 4 vectors of weight>=2 in F_2^3.
ok10 = False
for P in itertools.product(range(8), repeat=7):
    if all(bin(p).count('1') >= 2 for p in P) and len(set(P)) == 7:
        ok10 = True; break
assert not ok10
print('5. r<=10 excluded by Hamming bound and by exhaustive systematic [10,7,3] search; r=11 Hamming-feasible: OK')

# 6. invariant planes
planes = set()
for a in range(1, 128):
    for b in range(a + 1, 128):
        planes.add(frozenset((a, b, a ^ b)))
assert len(planes) == 2667
assert not any(frozenset(rot7(v) for v in P) == P for P in planes)
print('6. 2667 planes, none rotation-invariant -> every plane orbit has size 7 (381 orbits): OK')

# 7. routing counts on F_2^14
S = [(x << 7) | F[x] for x in range(128)]   # includes (0,0)
Sset = set(S)
pairs = {}
for i in range(1, 128):
    for j in range(i + 1, 128):
        z = S[i] ^ S[j]; pairs[z] = pairs.get(z, 0) + 1
trip = {}
for i in range(128):
    for j in range(i + 1, 128):
        sij = S[i] ^ S[j]
        for k in range(j + 1, 128):
            z = sij ^ S[k]; trip[z] = trip.get(z, 0) + 1
outside = [z for z in range(1, 1 << 14) if z not in Sset]
assert len(outside) == 16256
assert all(trip.get(z, 0) == 21 for z in outside)
npair = sum(1 for z in outside if pairs.get(z, 0) > 0)
assert max(pairs.values()) == 1 and npair == 8001
print(f'7. outside targets 16256, all with 21 triples; with a nonzero pair: {npair}, without: {16256 - npair}')
print('   -> cut values 3*21-1=62 on 8001 targets and 63 on 8255 (given the cited cut formula)')

# 8. orbit-pair recount (basis-free: wedges in the normal basis, Frobenius = rotation)
def wedge(a, b):  # alternating form a^b as a 21-bit vector indexed by pairs i<k
    v = 0; idx = 0
    for i in range(N):
        for k in range(i + 1, N):
            if ((a >> i & 1) & (b >> k & 1)) ^ ((a >> k & 1) & (b >> i & 1)): v |= 1 << idx
            idx += 1
    return v
def polar_vec(Fn, u):
    g = lambda x: par(u & Fn[x])
    v = 0; idx = 0
    for i in range(N):
        for k in range(i + 1, N):
            if g((1 << i) ^ (1 << k)) ^ g(1 << i) ^ g(1 << k) ^ g(0): v |= 1 << idx
            idx += 1
    return v
plist = sorted(planes, key=lambda P: sorted(P))
orbits = []; seen = set()
for P in plist:
    if P in seen: continue
    orb = []; Q = P
    for _ in range(7):
        seen.add(Q); orb.append(Q); Q = frozenset(rot7(v) for v in Q)
    orbits.append(orb)
assert len(orbits) == 381
def pw(P):
    a, b = sorted(P)[:2]; return wedge(a, b)
orbw = [[pw(P) for P in orb] for orb in orbits]
def reduce_basis(vecs):
    basis = {}
    for v in vecs:
        for bit in sorted(basis, reverse=True):
            if v >> bit & 1: v ^= basis[bit]
        if v:
            hb = v.bit_length() - 1
            for bit in list(basis):
                if basis[bit] >> hb & 1: basis[bit] ^= v
            basis[hb] = v
    return basis
def inspan(basis, v):
    for bit in sorted(basis, reverse=True):
        if v >> bit & 1: v ^= basis[bit]
    return v == 0
res = {}
for d in (3, 5, 9):
    Fn = [coord_of[gpow(elem_of[m], d)] for m in range(128)]
    targ = [polar_vec(Fn, 1 << i) for i in range(N)]
    assert gf2rank(targ) == 7
    cnt = 0
    for i in range(381):
        for j in range(i + 1, 381):
            B = reduce_basis(orbw[i] + orbw[j])
            if all(inspan(B, t) for t in targ): cnt += 1
    res[d] = cnt
print('8. valid unordered orbit pairs (x^3, x^5, x^9):', res[3], res[5], res[9])
assert (res[3], res[5], res[9]) == (215, 268, 239)
print('ALL GOLD7 GATE CHECKS PASSED')
