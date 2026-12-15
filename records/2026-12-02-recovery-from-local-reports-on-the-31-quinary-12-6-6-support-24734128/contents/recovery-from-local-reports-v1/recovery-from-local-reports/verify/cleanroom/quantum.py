"""Clean-room checks of the quantum statements on the 31 [12,6,6]_5 supports.
(1) 5-uniformity of every code state (any unit-modulus phases): distance 6 and OA strength 5.
(2) Schmidt ranks over all 924 six-site cuts for the 63 states (31 unphased, 31 stored quadratic
    phases, rational-phase M_28), and a permutation-invariant fingerprint separating all 63.
(3) 'hidden labels': for which stored quadratic phases are all 924 six-site marginals diagonal
    (hence equal for the 5^6 states with phases Q(u)+lambda.u, which are pairwise orthogonal).
(4) universal seven-site star A={1,2,3,4,5,8}: A and complement information sets on all 31 codes;
    shortened primal lines span C and dual lines span C-perp; star graph = Hamming graph H(6,5).
"""
import itertools, sys, time
from collections import Counter
import numpy as np
from f5 import *

SUBSETS6 = list(itertools.combinations(range(12), 6))

def find_prime(cond, start):
    p = start
    while True:
        if all(p % d for d in range(2, int(p**0.5) + 1)) and cond(p): return p
        p += 1

P_OM = find_prime(lambda p: p % 5 == 1, 2_000_003)      # contains primitive 5th roots
P_I = find_prime(lambda p: p % 4 == 1, 3_000_017)       # contains sqrt(-1), different from source's 1e9+9

def prim_root_of_unity(p, n):
    for g in range(2, p):
        x = pow(g, (p - 1) // n, p)
        if x != 1 and all(pow(x, n // d, p) != 1 for d in range(2, n + 1) if n % d == 0 and d < n) : return x

OM = prim_root_of_unity(P_OM, 5)
I4 = prim_root_of_unity(P_I, 4)
Z = (3 + 4 * I4) * pow(5, P_I - 2, P_I) % P_I   # z=(3+4i)/5
P_I2 = find_prime(lambda p: p % 4 == 1, 1_000_000_000_039)
I42 = prim_root_of_unity(P_I2, 4)
Z2 = (3 + 4 * I42) * pow(5, P_I2 - 2, P_I2) % P_I2

def det_mod(M, p):
    M = [list(r) for r in M]; n = len(M); d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] % p), None)
        if piv is None: return 0
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d = d * M[c][c] % p; inv = pow(M[c][c], p - 2, p)
        for r in range(c + 1, n):
            f = M[r][c] * inv % p
            if f: M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return d % p

def shortened(G, S):
    """basis (messages) of {u : uG supported inside S}."""
    comp = [i for i in range(12) if i not in S]
    return nullspace(G[:, comp].T)

second_prime_used = []
def schmidt_ranks(G, kind, q=None):
    """return list over SUBSETS6 of log5 Schmidt rank, exactly."""
    W = codewords(G)
    if kind == 'rational':
        m = (W * (5 ** np.arange(12))).sum(1)   # m(c) = sum 5^i digit(c_i), integer (< 5^12)
    out = []
    for A in SUBSETS6:
        B = [i for i in range(12) if i not in A]
        KA, KB = shortened(G, list(A)), shortened(G, B)
        da, db = KA.shape[0], KB.shape[0]
        assert da <= 1 and db <= 1
        blocks = 6 - da - db  # log5 number of blocks
        if da == 0 or db == 0 or kind == 'zero':
            out.append(blocks); continue
        # 5x5 blocks; representatives: cosets of span(KA,KB)
        x, y = KA[0], KB[0]
        R, piv = rref(np.vstack([x, y]))
        comp_free = [c for c in range(6) if c not in piv]
        full = 1
        ranks = Counter()
        for t in itertools.product(range(5), repeat=4):
            u0 = np.zeros(6, dtype=np.int64); u0[comp_free] = t
            U = np.array([(u0 + s * x + r * y) % 5 for s in range(5) for r in range(5)])
            if kind == 'quad':
                e = quad(q, U).reshape(5, 5)
                rank1 = all((e[s, r] + e[0, 0] - e[s, 0] - e[0, r]) % 5 == 0 for s in range(5) for r in range(5))
                d = det_mod([[pow(OM, int(e[s, r]), P_OM) for r in range(5)] for s in range(5)], P_OM)
            else:
                cw = (U @ G) % 5
                mv = [int(v) for v in (cw * (5 ** np.arange(12))).sum(1)]
                ex = [[mv[s * 5 + r] ** 2 for r in range(5)] for s in range(5)]
                rank1 = all(ex[s][r] + ex[0][0] == ex[s][0] + ex[0][r] for s in range(5) for r in range(5))
                d = det_mod([[pow(Z, ex[s][r] % (P_I - 1), P_I) for r in range(5)] for s in range(5)], P_I)
                if not d and not rank1:
                    d = det_mod([[pow(Z2, ex[s][r] % (P_I2 - 1), P_I2) for r in range(5)] for s in range(5)], P_I2)
                    if d: second_prime_used.append(A)
            if d: ranks[5] += 1
            elif rank1: ranks[1] += 1
            else: ranks['?'] += 1
        assert '?' not in ranks, ('undetermined block rank', A)
        if ranks[5] == 625: out.append(blocks + 1)      # 625 blocks of rank 5 -> 5^4 * 5
        elif ranks[1] == 625: out.append(blocks)
        else: raise RuntimeError(('mixed blocks', A, ranks))
    return out

def fingerprint(r):
    glob = tuple(sorted(Counter(r).items()))
    per_site = tuple(sorted(tuple(sorted(Counter(v for A, v in zip(SUBSETS6, r) if i in A).items())) for i in range(12)))
    per_pair = tuple(sorted(tuple(sorted(Counter(v for A, v in zip(SUBSETS6, r) if i in A and j in A).items()))
                            for i, j in itertools.combinations(range(12), 2)))
    return (glob, per_site, per_pair)

def main():
    t0 = time.time()
    codes = load_codes(); phases = load_phases()
    print('primes: omega field p=%d (omega=%d), Gaussian field p=%d (i=%d, z=%d)' % (P_OM, OM, P_I, I4, Z))
    # (1)
    for name, G, _ in codes:
        for S in itertools.combinations(range(12), 5):
            assert rank(G[:, list(S)]) == 5      # projection onto any 5 sites is onto (equal fibres 5^1)
    print('(1) all 31 codes: every 5-site projection surjective (OA strength 5) and d=6 -> every code state is 5-uniform for any unit-modulus phases')
    # (2)
    states = {}
    for name, G, _ in codes:
        states[name] = schmidt_ranks(G, 'zero')
    for name, G, _ in codes:
        states[name + '_phased'] = schmidt_ranks(G, 'quad', phases[name])
    G28 = dict((n, g) for n, g, _ in codes)['M_28']
    states['M_28_rational'] = schmidt_ranks(G28, 'rational')
    print('    rational blocks needing the second prime (det = 0 mod first prime):', len(second_prime_used), 'P_I2=%d' % P_I2)
    rows = []
    for k, r in states.items():
        c = Counter(r); rows.append((k, c[4], c[5], c[6]))
    fps = {k: fingerprint(r) for k, r in states.items()}
    print('(2) state,rank625,rank3125,rank15625 (six-site subsets, complements counted separately)')
    for row in rows: print('   ', ','.join(map(str, row)))
    print('    distinct fingerprints: %d of %d states' % (len(set(fps.values())), len(fps)))
    # which phased states attain the support ceiling (rank = 5^(6 - #nonzero shortened sides... ) on every cut
    ceil_ok = []
    for name, G, _ in codes:
        ok = True
        for A, rv in zip(SUBSETS6, states[name + '_phased']):
            B = [i for i in range(12) if i not in A]
            ceiling = min(6 - shortened(G, list(A)).shape[0], 6 - shortened(G, B).shape[0])
            if rv != ceiling: ok = False
        ceil_ok.append((name, ok))
    print('    quadratic phase attains support ceiling on all 924 cuts:', sum(o for _, o in ceil_ok), 'supports; failing:', [n for n, o in ceil_ok if not o])
    # (3)
    hidden = []
    for name, G, _ in codes:
        q = phases[name]; alldiag = True
        for A in SUBSETS6:
            B = [i for i in range(12) if i not in A]
            KA, KB = shortened(G, list(A)), shortened(G, B)
            if KA.shape[0] == 0: continue
            if KB.shape[0] == 0: alldiag = False; break
            a = KA[0]; b = KB[0]
            # off-diagonal entry for every nonzero multiple of a, every fibre representative u
            for s in range(1, 5):
                U = MSG                      # all messages; fibre of u under projection to A is u+<b>
                E = np.stack([(quad(q, (U + t * b) % 5) - quad(q, (U + t * b + s * a) % 5)) % 5 for t in range(5)], 1)
                E.sort(1)
                if not (E == np.arange(5)).all(): alldiag = False
            if not alldiag: break
        if alldiag: hidden.append(name)
    print('(3) supports whose stored quadratic-phase state has ALL 924 six-site marginals diagonal (=> 5^6 orthogonal states Q+lambda.u share them):', hidden)
    # orthogonality of the lambda family: <psi_l|psi_m> = 5^-6 sum_u w^{(m-l).u} = 0 for l != m (character orthogonality), checked for all lambda vs 0:
    tot = Counter()
    for lam in MSG[1:]:
        c = np.bincount((MSG @ lam) % 5, minlength=5)
        assert (c == 3125).all()
    print('    character sums: for every nonzero lambda, lambda.u takes each value 3125 times -> 15,625 mutually orthogonal states')
    # (4)
    A = [0, 1, 2, 3, 4, 7]; B = [5, 6, 8, 9, 10, 11]
    oriented = 0
    for S in SUBSETS6:
        Sc = [i for i in range(12) if i not in S]
        if all(rank(G[:, list(S)]) == 6 and rank(G[:, Sc]) == 6 for _, G, _ in codes): oriented += 1
    for name, G, _ in codes:
        assert rank(G[:, A]) == 6 and rank(G[:, B]) == 6
        H = nullspace(G)
        prim, dual = [], []
        GB_inv_coords = []
        for b in B:
            D = A + [b]
            L = shortened(G, D); assert L.shape[0] == 1
            prim.append(L[0])
            comp = [i for i in range(12) if i not in D]
            # dual words supported in D: h with h.G^T=0 and h_comp=0  <=> h in nullspace(G_D)
            hD = nullspace(G[:, D]); assert hD.shape[0] == 1
            dual.append(hD[0])
            # in B-coordinates the primal word is a multiple of the unit vector at b
            wB = ((L[0] @ G) % 5)[B]
            assert sum(1 for v in wB if v) == 1 and wB[B.index(b)]
        assert rank(np.array(prim)) == 6 and rank(np.array(dual)) == 6
    print('(4) star A={1,2,3,4,5,8}: A and complement are information sets in all 31 codes; the six primal lines span C,'
          ' each is a unit direction in B-coordinates (graph = Hamming graph H(6,5)); the six dual lines span C-perp. '
          'Six-subsets S with S and complement information sets in all 31 codes: %d' % oriented)
    print('elapsed %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
