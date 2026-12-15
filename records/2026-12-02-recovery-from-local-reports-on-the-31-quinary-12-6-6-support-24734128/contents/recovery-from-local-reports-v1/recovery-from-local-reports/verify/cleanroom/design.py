"""Clean-room check of the Gold-design factorial claims (concept-links design/README.md):
 31 factors: intercept+mains+pairs+triples (4992 coefficients) identifiable from 6 batches of 1024 runs,
   batch h has run (u,v) sign for factor x: (-1)^{Tr(ux+vx^3)+<h, x^5>};  6 needed within the family.
 127 factors: 341504 coefficients from 22 batches (we search our own shift set: 0 + three Frobenius orbits).
Column for effect set T factorises: base character (a,b)=(sum x, sum x^3) times batch sign (-1)^{<h,w>}, w=sum x^5.
Distinct base characters are orthogonal within each batch, so rank = sum over (a,b)-groups of rank of the
|H| x |group| matrix [(-1)^{<h,w>}].
"""
import itertools, sys, time
from collections import defaultdict
import numpy as np

def gf(n, poly):
    q = 1 << n
    def mul(a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a & q: a ^= poly
        return r
    return q, mul

def tr(x, n, mul):
    t, y = 0, x
    for _ in range(n):
        t ^= y; y = mul(y, y)
    assert t in (0, 1)
    return t

def groups(n, poly):
    q, mul = gf(n, poly)
    cube = [mul(x, mul(x, x)) for x in range(q)]
    fifth = [mul(cube[x], mul(x, x)) for x in range(q)]
    G = defaultdict(list)
    xs = range(1, q)
    for k in range(4):
        for T in itertools.combinations(xs, k):
            a = b = w = 0
            for x in T: a ^= x; b ^= cube[x]; w ^= fifth[x]
            G[(a, b)].append(w)
    return q, mul, G

def rank_mod(M, p=2_147_483_629):
    M = np.array(M, dtype=object) % p; r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c] % p), None)
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return r

def batched_fullrank(A, p=1_000_003):
    """A: (g, m, k) integer arrays; returns bool per g whether rank == k mod p (=> rank k over Q)."""
    A = A.astype(np.int64) % p
    g, m, k = A.shape; ok = np.ones(g, bool); rowused = np.zeros((g, m), bool)
    for c in range(k):
        cand = (A[:, :, c] != 0) & ~rowused
        has = cand.any(1); ok &= has
        piv = np.argmax(cand, 1)
        idx = np.arange(g)
        prow = A[idx, piv, :]                                      # (g,k)
        inv = np.array([pow(int(v), p - 2, p) if v else 0 for v in prow[:, c]], dtype=np.int64)
        prow = (prow * inv[:, None]) % p
        f = A[:, :, c].copy(); f[idx, piv] = 0; f[~has] = 0
        A = (A - (f[:, :, None] * prow[:, None, :]) % p) % p
        A[idx, piv, :] = np.where(has[:, None], prow, A[idx, piv, :])
        rowused[idx, piv] |= has
    return ok

def pair_trace(n, mul):
    return lambda h, w: tr(mul(h, w), n, mul)

def pair_dot(h, w):
    return bin(h & w).count('1') & 1

def main():
    t0 = time.time()
    # ---- 31 factors
    for poly in (0b100101, 0b101001, 0b101111, 0b110111, 0b111011, 0b111101):  # all irreducible quintics
        q, mul, G = groups(5, poly)
        sizes = sorted(len(v) for v in G.values())
        assert sum(sizes) == 4992 and sizes.count(1) >= 32
        big = [v for v in G.values() if len(v) > 1]
        assert len(big) == 992 and all(len(v) == 5 for v in big)
        # mains + intercept are singletons (distinct base labels)
        for name, pairing in (('trace', pair_trace(5, mul)), ('dot', pair_dot)):
            H = [0, 1, 2, 4, 8, 16]
            ok = all(rank_mod([[(-1) ** pairing(h, w) for w in v] for h in H]) == len(v) for v in G.values())
            # differences within groups
            diffs = set()
            for v in big:
                for x, y in itertools.combinations(v, 2): diffs.add(x ^ y)
            print(f'q=32 poly={poly:#b} pairing={name}: groups 992x5 (+{sizes.count(1)} singletons); '
                  f'H=(0,1,2,4,8,16) full rank 4992: {ok}; nonzero label differences occurring inside groups: {len(diffs - {0})}/31')
    # lower bound inside the family: any 5 shifts -> affine span <= 4 dims -> some nonzero d with <h-h0,d>=0 ... needs pairing
    # (the occurrence of all 31 differences printed above is the needed ingredient for either nondegenerate pairing)
    print('counting bound: 4992/1024 = 4.875 -> at least 5 batches of 1024 runs for any design')
    # ---- 127 factors
    n, poly = 7, 0b10000011  # x^7+x+1
    q, mul, G = groups(n, poly)
    sizes = sorted(len(v) for v in G.values())
    big = [k for k, v in G.items() if len(v) > 1]
    print('q=128: coefficients', sum(sizes), 'groups of size>1:', len(big), 'sizes', set(len(G[k]) for k in big))
    sq = lambda x: mul(x, x)
    # Frobenius orbits on F128*
    seen = set(); orbits = []
    for x in range(1, q):
        if x in seen: continue
        o = []; y = x
        while y not in o: o.append(y); y = sq(y)
        seen |= set(o); orbits.append(o)
    assert sorted(map(len, orbits)) == [1] + [7] * 18
    orbits = [o for o in orbits if len(o) == 7]
    # groups up to Frobenius (H Frobenius-invariant & trace pairing => enough to test one group per orbit)
    reps = {}; 
    for (a, b) in big:
        key = min(((a, b),) + tuple((lambda A, B: (A, B))(*[ (lambda z: z)(0) for _ in range(2)]) for _ in []))
    seenk = set(); rep_keys = []
    for k in big:
        if k in seenk: continue
        a, b = k; orb = []
        for _ in range(7):
            orb.append((a, b)); a, b = sq(a), sq(b)
        seenk |= set(orb); rep_keys.append(k)
    print('group orbits under Frobenius:', len(rep_keys))
    W = np.array([G[k] for k in rep_keys])          # (g, 21)
    TR = np.array([[tr(mul(h, w), n, mul) for w in range(q)] for h in range(q)], dtype=np.int64)  # pairing table
    found = []
    for combo in itertools.combinations(range(18), 3):
        H = [0] + [h for i in combo for h in orbits[i]]
        A = 1 - 2 * TR[np.array(H)][:, W]           # (22, g, 21)
        A = np.transpose(A, (1, 0, 2))               # (g, 22, 21)
        if batched_fullrank(A).all():
            found.append(combo)
            if len(found) == 1:
                # confirm on ALL 16256 groups (not just orbit representatives) with an independent prime
                Wall = np.array([G[k] for k in big])
                Aall = np.transpose(1 - 2 * TR[np.array(H)][:, Wall], (1, 0, 2))
                assert batched_fullrank(Aall, p=998_244_353).all()
                print('first working shift set (field x^7+x+1, trace pairing): 0 + orbits of',
                      [orbits[i][0] for i in combo], '-> all 16256 groups full rank 21 => rank 341504 with 22*16384 runs')
    print(f'{len(found)} of 816 choices of three Frobenius orbits (plus 0) give full rank')
    print('elapsed %.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()
