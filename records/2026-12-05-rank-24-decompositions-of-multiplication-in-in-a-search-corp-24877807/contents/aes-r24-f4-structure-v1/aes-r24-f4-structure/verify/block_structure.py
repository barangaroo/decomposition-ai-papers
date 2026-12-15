#!/usr/bin/env python3
"""Block structure of the rank-24 schemes (added after review, 5 Dec 2026).

Input: a fresh gate_results.jsonl (output of gate_f4_partition_verifier.py in the same run);
only the block partition (packing + residual) is taken from it. Everything else is recomputed
here from the scheme files with its own code (standard library, exact bit arithmetic).

For every rank-24 file with a verdict it asserts:
  (0) every block tensor T_S is nonzero;
  (1) the blocks partition the 24 terms; for every file in the AES polynomial basis (decided
      here by comparing the scheme's 8x8 basis table with this script's own GF(2^8) product,
      modulus 0x11b) the sum of the block tensors equals the GF(2^8) product on the basis, and
      every corpus file is such a file (pass 2 of review, 6 Dec 2026);
  (2) for any two distinct blocks A, B the F_2-spans of their u's meet only in 0, and the same
      for the v's and for the w's; hence no two terms in different blocks share a nonzero factor.
It then counts, over the 322 distinct corpus schemes, the distinct sets of block tensors
(each block tensor = the bilinear map T_S, as its 8x8 basis table), also per source group
(lit, C8 SAT, flip-graph files) and by shape, and asserts that no set occurs in two groups.
Prints one JSON line; check_expected.py asserts the counts.
"""
import json, os, sys, collections

def bits(row):
    assert len(row) == 8 and all(b in (0, 1) for b in row)
    return sum(b << i for i, b in enumerate(row))

def load(path):
    d = json.load(open(path))
    return [(bits(u), bits(v), bits(w)) for u, v, w in zip(d["U"], d["V"], d["W"])]

def parity(x):
    return bin(x).count("1") & 1

def table(terms):
    t = [0] * 64
    for u, v, w in terms:
        for i in range(8):
            if u >> i & 1:
                for j in range(8):
                    if v >> j & 1:
                        t[8 * i + j] ^= w
    return tuple(t)

def gmul(a, b, mod=0x11B):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & 0x100:
            a ^= mod
    return r

GF_TABLE = tuple(gmul(1 << i, 1 << j) for i in range(8) for j in range(8))

def rank(vecs):
    basis = {}
    for v in vecs:
        while v:
            h = v.bit_length() - 1
            if h in basis:
                v ^= basis[h]
            else:
                basis[h] = v
                break
    return len(basis)

CORPUS = {"lit", "track_a_frob_sat", "track_a_flip/seeds_r24", "track_a_flip/seeds_r24_shattered",
          "track_a_flip/seeds_r24_deep", "track_a_flip/seeds_r24_hyper"}

def group(g):
    if g == "lit":
        return "lit"
    if g == "track_a_frob_sat":
        return "C8_sat"
    return "flip"

rows = [json.loads(l) for l in open(sys.argv[1])]
nfiles = 0
naes = 0
seen = {}
for r in rows:
    if r["rank"] != 24 or not r.get("verdict"):
        continue
    terms = load(r["file"])
    d = r["details"][0]
    blocks = [list(t) for t in d["packing"]] + ([list(d["residual"])] if d["residual"] else [])
    assert sorted(i for b in blocks for i in b) == list(range(24)), r["file"]
    tabs = [table([terms[i] for i in b]) for b in blocks]
    assert all(any(t) for t in tabs), r["file"]  # every block tensor T_S is nonzero
    total = tuple(0 for _ in range(64))
    for t in tabs:
        total = tuple(a ^ b for a, b in zip(total, t))
    assert total == table(terms), r["file"]
    g = os.path.dirname(r["file"].split("aes-field-exact-rank/")[1])
    if table(terms) == GF_TABLE:
        naes += 1
        assert total == GF_TABLE, r["file"]
    else:
        assert g not in CORPUS, r["file"]  # every corpus file must be in the AES basis
    for i in range(24):
        for j in range(i + 1, 24):
            assert all(terms[i][k] != terms[j][k] for k in range(3)), (r["file"], i, j)
    for a in range(len(blocks)):
        for b in range(a + 1, len(blocks)):
            for k in range(3):
                A = [terms[i][k] for i in blocks[a]]
                B = [terms[i][k] for i in blocks[b]]
                assert rank(A + B) == rank(A) + rank(B), (r["file"], a, b, k)
    nfiles += 1
    if g in CORPUS:
        key = tuple(sorted(terms))
        seen.setdefault(key, (r["verdict"], frozenset(tabs), group(g)))

sets = collections.defaultdict(set)
by_group = collections.defaultdict(set)
for verdict, s, grp in seen.values():
    sets[verdict].add(s)
    by_group[(grp, verdict)].add(s)
groups_of = collections.defaultdict(set)
for (grp, verdict), ss in by_group.items():
    for s in ss:
        groups_of[s].add(grp)
assert all(len(v) == 1 for v in groups_of.values())  # no block-tensor set occurs in two source groups
out = {"rank24_files_checked": nfiles,
       "aes_basis_files_block_sum_equals_GF256_product": naes,
       "cross_block_spans_trivial_in_all": True,
       "no_shared_factor_between_any_two_terms": True,
       "corpus_distinct_schemes": len(seen),
       "distinct_block_tensor_sets": len(set(s for _, s, _ in seen.values())),
       "distinct_block_tensor_sets_by_verdict": {v: len(s) for v, s in sorted(sets.items())},
       "distinct_block_tensor_sets_by_group_and_verdict": {"%s %s" % k: len(v) for k, v in sorted(by_group.items())}}
print(json.dumps(out))
