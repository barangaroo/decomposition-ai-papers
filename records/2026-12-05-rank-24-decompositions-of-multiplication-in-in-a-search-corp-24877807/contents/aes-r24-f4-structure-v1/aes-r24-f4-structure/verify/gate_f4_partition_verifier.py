#!/usr/bin/env python3
"""Gate clean-room verifier (written without reading the earlier lab search or verifier source code).

Question: does every rank-24 bilinear F_2-decomposition of multiplication in
F_256 = F_2[x]/(x^8+x^4+x^3+x+1) in the lab corpus split its 24 terms into
blocks, each of which is an F_4-bilinear map (F_4 = the unique subfield of F_256),
of one of two shapes:
  (a) 8 blocks of 3 terms, each block of F_2-dims (2,2,2)  [F_4-rank-1 product]
  (b) 5 such 3-term blocks + one 9-term block of F_2-dims (4,4,4), F_4-bilinear and
      nonsingular (no zero divisors on the quotient by its left/right kernels)?

Conventions (from the scheme files): T[i][j][k] = sum_r U[r][i] V[r][j] W[r][k] mod 2,
where e_i * e_j = sum_k T[i][j][k] e_k and e_i = x^i.
Pure stdlib, exact integer/bit arithmetic only.
(5 Dec 2026, after review: the associativity test now checks all 512 basis triples
instead of a sample; nothing else changed.)
"""
import json, sys, os, glob, itertools, hashlib

AES = 0x11B

def gmul(a, b, mod=AES):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= mod
    return r

def par(x):
    return bin(x).count("1") & 1

def vec2int(v):
    assert len(v) == 8 and all(b in (0, 1) for b in v), v
    return sum(b << i for i, b in enumerate(v))

def load(path):
    d = json.load(open(path))
    U = [vec2int(r) for r in d["U"]]
    V = [vec2int(r) for r in d["V"]]
    W = [vec2int(r) for r in d["W"]]
    assert len(U) == len(V) == len(W)
    return d, list(zip(U, V, W))

def evalT(terms, x, y):
    out = 0
    for u, v, w in terms:
        if par(u & x) and par(v & y):
            out ^= w
    return out

def scheme_product(terms):
    """multiplication table on basis implied by the scheme."""
    return [[evalT(terms, 1 << i, 1 << j) for j in range(8)] for i in range(8)]

def mul_from_table(tab, x, y):
    out = 0
    for i in range(8):
        if x >> i & 1:
            for j in range(8):
                if y >> j & 1:
                    out ^= tab[i][j]
    return out

def is_field_of_order_256(tab):
    # commutative, associative, has identity, every nonzero element invertible
    m = lambda a, b: mul_from_table(tab, a, b)
    for i in range(8):
        for j in range(8):
            if tab[i][j] != tab[j][i]:
                return False, "noncommutative"
    # associativity is trilinear, so the 8^3 = 512 basis triples are a complete test
    for i in range(8):
        for j in range(8):
            for k in range(8):
                a, b, c = 1 << i, 1 << j, 1 << k
                if m(m(a, b), c) != m(a, m(b, c)):
                    return False, "nonassociative"
    one = [e for e in range(1, 256) if all(m(e, 1 << i) == 1 << i for i in range(8))]
    if len(one) != 1:
        return False, "no identity"
    for a in range(1, 256):
        if not any(m(a, b) == one[0] for b in range(1, 256)):
            return False, "non-invertible %d" % a
    return True, one[0]

def span(vecs):
    basis = []  # reduced echelon by leading bit
    for v in vecs:
        for b in basis:
            if v ^ b < v:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(reverse=True)
    return basis

def rank(vecs):
    return len(span(vecs))

def in_span(basis, v):
    for b in sorted(basis, reverse=True):
        if v ^ b < v:
            v ^= b
    return v == 0

class F4Structure:
    def __init__(self, tab, one):
        self.tab = tab
        m = lambda a, b: mul_from_table(tab, a, b)
        roots = [a for a in range(256) if m(a, a) ^ a ^ one == 0]
        assert len(roots) == 2, roots
        self.omega = roots[0]
        self.roots = roots
        self.mulw = lambda x: m(self.omega, x)
        # dual action on functionals: (u.omega)(x) = u(omega x)
        self.dualw = {}
        for u in range(256):
            self.dualw[u] = sum(par(u & self.mulw(1 << i)) << i for i in range(8))

def block_is_f4_bilinear(block, f4):
    for i in range(8):
        x = 1 << i
        for j in range(8):
            y = 1 << j
            t = evalT(block, x, y)
            wt = f4.mulw(t)
            if evalT(block, f4.mulw(x), y) != wt or evalT(block, x, f4.mulw(y)) != wt:
                return False
    return True

def dims(block):
    return (rank([t[0] for t in block]), rank([t[1] for t in block]), rank([t[2] for t in block]))

def spans_invariant(block, f4):
    Ub = span([t[0] for t in block]); Vb = span([t[1] for t in block]); Wb = span([t[2] for t in block])
    return (all(in_span(Ub, f4.dualw[u]) for u in Ub),
            all(in_span(Vb, f4.dualw[v]) for v in Vb),
            all(in_span(Wb, f4.mulw(w)) for w in Wb))

def nonsingular_on_quotient(block):
    """T_S(x,y)=0 iff x in left kernel or y in right kernel (checked over all 256x256 pairs)."""
    Us = [t[0] for t in block]; Vs = [t[1] for t in block]
    lk = [x for x in range(256) if all(par(u & x) == 0 for u in Us)]
    rk = [y for y in range(256) if all(par(v & y) == 0 for v in Vs)]
    lks, rks = set(lk), set(rk)
    zeros = 0
    for x in range(256):
        if x in lks:
            continue
        for y in range(256):
            if y in rks:
                continue
            if evalT(block, x, y) == 0:
                zeros += 1
    return zeros == 0, zeros, len(lk), len(rk)

def all_partitions(R, triples):
    """all packings of disjoint triples that are maximal in size (exact search)."""
    best = [0, []]
    trip_by_min = {}
    for t in triples:
        trip_by_min.setdefault(min(t), []).append(t)
    # exact max set packing via DFS over elements: each element either uncovered or covered by a triple with it as min
    res = []
    def dfs(i, used, chosen):
        if i == R:
            k = len(chosen)
            if k > best[0]:
                best[0] = k; best[1] = [list(chosen)]
            elif k == best[0]:
                best[1].append(list(chosen))
            return
        # bound
        remaining = sum(1 for e in range(i, R) if not (used >> e & 1))
        if len(chosen) + remaining // 3 < best[0]:
            return
        if used >> i & 1:
            dfs(i + 1, used, chosen); return
        for t in trip_by_min.get(i, []):
            mask = (1 << t[0]) | (1 << t[1]) | (1 << t[2])
            if used & mask == 0:
                chosen.append(t); dfs(i + 1, used | mask, chosen); chosen.pop()
        dfs(i + 1, used, chosen)
    dfs(0, 0, [])
    return best[0], best[1]

def analyze(path, require_aes=True):
    d, terms = load(path)
    R = len(terms)
    tab = scheme_product(terms)
    aes_tab = [[gmul(1 << i, 1 << j) for j in range(8)] for i in range(8)]
    out = {"file": path, "rank": R, "is_aes_0x11b": tab == aes_tab}
    if out["is_aes_0x11b"]:
        # full 65536-pair check on top of the 512-entry check
        out["full_256x256_check"] = all(mul_from_table(tab, x, y) == gmul(x, y) for x in range(256) for y in range(256))
    fld, one = is_field_of_order_256(tab)
    out["defines_field_256"] = fld
    if not fld:
        return out
    f4 = F4Structure(tab, one)
    triples = []
    for t in itertools.combinations(range(R), 3):
        blk = [terms[i] for i in t]
        if dims(blk) == (2, 2, 2) and block_is_f4_bilinear(blk, f4):
            triples.append(t)
    out["f4_bilinear_222_triples"] = len(triples)
    k, packs = all_partitions(R, triples)
    out["max_disjoint_f4_triples"] = k
    out["num_max_packings"] = len(packs)
    verdict = None
    details = []
    for pk in packs:
        covered = set(i for t in pk for i in t)
        rest = [i for i in range(R) if i not in covered]
        if not rest:
            # also double-check each block's spans are F4-invariant (should follow)
            inv = all(all(spans_invariant([terms[i] for i in t], f4)) for t in pk)
            details.append({"packing": pk, "residual": [], "spans_invariant": inv})
            if inv:
                verdict = "F4^%d" % k
        else:
            blk = [terms[i] for i in rest]
            dm = dims(blk)
            bil = block_is_f4_bilinear(blk, f4)
            inv = spans_invariant(blk, f4)
            ns = nonsingular_on_quotient(blk) if dm == (4, 4, 4) else (False, None, None, None)
            details.append({"packing": pk, "residual": rest, "residual_dims": dm, "residual_f4_bilinear": bil,
                            "residual_spans_invariant": inv, "residual_nonsingular": ns[0], "residual_zero_pairs": ns[1]})
            if len(rest) == 9 and dm == (4, 4, 4) and bil and all(inv) and ns[0] and verdict is None:
                verdict = "F4^%d x F16" % k
    out["verdict"] = verdict
    out["details"] = details[:3]
    out["num_details"] = len(details)
    return out

def term_multiset_key(path):
    _, terms = load(path)
    return hashlib.sha256(json.dumps(sorted(terms)).encode()).hexdigest()

if __name__ == "__main__":
    files = sys.argv[1:]
    for f in files:
        r = analyze(f)
        r["multiset_sha"] = term_multiset_key(f)
        print(json.dumps(r), flush=True)
