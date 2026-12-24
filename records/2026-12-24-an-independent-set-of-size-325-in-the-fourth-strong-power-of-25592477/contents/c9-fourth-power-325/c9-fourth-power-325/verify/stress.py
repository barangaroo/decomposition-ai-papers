#!/usr/bin/env python3
"""Stress tests: try to break the checks of Theorem 1, Lemma 1 and Proposition 2.

1. Independent recomputation of Theorem 1 by a third method (bit masks of closed neighbourhoods),
   sharing no code with check_pairs.py or check_cubes.py.
2. Lemma 1 on every pair of residues mod 9, and on 20,000 random pairs of words.
3. Boundary cases: the product code (324 words) must pass the independence part of both checks
   and be refused only for its size; the 18-word set of the second power and the 81-word code of
   the third power are tested by the third method.
4. Mutations that must be rejected by both checks: a repeated word, a word replaced by a
   neighbour of another word (40 cases, including wrap-around neighbours), coordinates 9 and -1,
   a wrong N, a wrong m, one word removed; and, by the third method, all 6,236 one-word additions.
5. Proposition 2(c),(d) recomputed on 4,000 random elements of the group G applied directly.
6. Refusal of python -O by every program.

Usage: python3 stress.py.  The last line is printed only after every assertion has held.
"""
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("AssertionError: this check relies on assertions; run without -O")

HERE = os.path.dirname(os.path.abspath(__file__))
M, K = 9, 4
rng = random.Random(20261224)


def code(w):
    c = 0
    for x in w:
        c = c * M + x % M
    return c


NEIGH = None


def neighbourhood_masks():
    """Bit mask of the closed neighbourhood of every word, built from the 81 offsets in {-1,0,1}^4."""
    masks = []
    offs = list(itertools.product((-1, 0, 1), repeat=K))
    for w in itertools.product(range(M), repeat=K):
        b = 0
        for o in offs:
            b |= 1 << code([w[i] + o[i] for i in range(K)])
        masks.append(b)
    return masks


def independent_by_masks(words):
    """Third method: a set is independent iff no word lies in the closed neighbourhood of an earlier one."""
    seen = 0
    for w in words:
        c = code(w)
        if (seen >> c) & 1:
            return False
        seen |= NEIGH[c]
    return True


def run(prog, cert):
    r = subprocess.run([sys.executable, "-B", os.path.join(HERE, prog), cert], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def write_cert(words, m=M, k=K, n=None):
    fd, path = tempfile.mkstemp(suffix=".json")
    with os.fdopen(fd, "w") as f:
        json.dump({"m": m, "k": k, "N": len(words) if n is None else n, "words": [list(w) for w in words]}, f)
    return path


def must_reject(words, why, **kw):
    path = write_cert(words, **kw)
    try:
        for prog in ("check_pairs.py", "check_cubes.py"):
            rc, out = run(prog, path)
            assert rc != 0 and "independent set of size" not in out, (prog, why, out[-300:])
    finally:
        os.remove(path)


def main():
    global NEIGH
    NEIGH = neighbourhood_masks()
    with open(os.path.join(HERE, "c9_power4_325.json"), encoding="utf-8") as f:
        S = [tuple(w) for w in json.load(f)["words"]]
    assert len(S) == 325

    # 1. third method on the certificate
    assert independent_by_masks(S)
    assert independent_by_masks(list(reversed(S)))
    print("1. third method (closed-neighbourhood masks): the 325 words are independent")

    # 2. Lemma 1
    def adj1(a, b):
        return (a - b) % M in (0, 1, M - 1)

    def meet1(a, b):
        return bool({a % M, (a + 1) % M} & {b % M, (b + 1) % M})

    for a in range(M):
        for b in range(M):
            assert adj1(a, b) == meet1(a, b)
    for _ in range(20000):
        u = tuple(rng.randrange(M) for _ in range(K))
        v = tuple(rng.randrange(M) for _ in range(K)) if rng.random() < 0.5 else \
            tuple((x + rng.choice((-1, 0, 1))) % M for x in u)
        if u == v:
            continue
        adj = all(adj1(a, b) for a, b in zip(u, v))
        cu = {tuple((u[i] + e[i]) % M for i in range(K)) for e in itertools.product((0, 1), repeat=K)}
        cv = {tuple((v[i] + e[i]) % M for i in range(K)) for e in itertools.product((0, 1), repeat=K)}
        assert adj == bool(cu & cv)
    print("2. Lemma 1: adjacency equals cube intersection on all 81 residue pairs and 20,000 random word pairs")

    # 3. boundary cases
    A = (0, 2, 4, 6)
    L = [(a, b, (2 * a + 4 * b) % M) for a in range(M) for b in range(M)]
    P = [(x,) + c for x in A for c in L]
    assert independent_by_masks(P)
    path = write_cert(P)
    try:
        for prog in ("check_pairs.py", "check_cubes.py"):
            rc, out = run(prog, path)
            assert rc != 0 and "not larger than the product code" in out, out
            assert "confusable" not in out and "overlap" not in out, out
    finally:
        os.remove(path)
    # the 18-word set of the second power and the 81-word code of the third power, in their own dimension
    def indep_dim(words, k):
        for u, v in itertools.combinations(words, 2):
            if all((a - b) % M in (0, 1, M - 1) for a, b in zip(u, v)):
                return False
        return len(set(words)) == len(words)

    two = [(x, (2 * x + c) % M) for x in range(M) for c in (0, 4)]
    assert len(two) == 18 and indep_dim(two, 2)
    assert len(set(L)) == 81 and indep_dim(L, 3)
    assert not indep_dim(two + [(0, 1)], 2)
    print("3. boundary: product code (324) independent and refused only for its size; 18-set and 81-code independent")

    # 4. mutations
    must_reject([S[1]] + S[1:], "repeated word")
    rejected = 0
    pairs = [(i, j) for i in range(len(S)) for j in range(len(S)) if i != j]
    rng.shuffle(pairs)
    wrap_cases = 0
    for i, j in pairs:
        if rejected >= 40:
            break
        o = tuple(rng.choice((-1, 0, 1)) for _ in range(K))
        if not any(o):
            continue
        new = tuple((S[j][t] + o[t]) % M for t in range(K))
        if new in set(S):
            continue
        wraps = any((S[j][t] == 0 and o[t] == -1) or (S[j][t] == M - 1 and o[t] == 1) for t in range(K))
        if rejected >= 30 and not wraps:
            continue
        wrap_cases += wraps
        mutated = S[:i] + [new] + S[i + 1:]
        assert not independent_by_masks(mutated)
        must_reject(mutated, "neighbour of word %d" % j)
        rejected += 1
    assert rejected == 40 and wrap_cases >= 10, (rejected, wrap_cases)
    bad = list(S)
    bad[5] = (bad[5][0], bad[5][1], 9, bad[5][3])
    must_reject(bad, "coordinate 9")
    bad[5] = (bad[5][0], bad[5][1], -1, bad[5][3])
    must_reject(bad, "coordinate -1")
    must_reject(S, "wrong N", n=326)
    must_reject(S, "wrong m", m=8)
    must_reject(S[:-1], "324 words")
    Sset = set(S)
    additions = 0
    for v in itertools.product(range(M), repeat=K):
        if v in Sset:
            continue
        assert not independent_by_masks(S + [v])
        additions += 1
    assert additions == 6236
    print("4. mutations: repeated word, 40 neighbour replacements (%d wrap-around), coordinates 9 and -1, "
          "wrong N, wrong m, 324 words all rejected by both checks; all 6,236 additions rejected" % wrap_cases)

    # 5. random group elements applied directly
    dih = [(s, t) for s in (1, -1) for t in range(M)]
    fixed = 0
    worst = 0
    for trial in range(4000):
        perm = list(range(K))
        rng.shuffle(perm)
        maps = [rng.choice(dih) for _ in range(K)]
        g = lambda w: tuple((maps[i][0] * w[perm[i]] + maps[i][1]) % M for i in range(K))
        imgS = {g(w) for w in S}
        identity = perm == list(range(K)) and all(mp == (1, 0) for mp in maps)
        assert (imgS == Sset) == identity
        imgP = [g(w) for w in P]
        assert independent_by_masks(imgP)
        worst = max(worst, len(Sset & set(imgP)))
        fixed += identity
    assert worst <= 35
    print("5. 4,000 random group elements: none but the identity fixes S; images of P meet S in at most %d words" % worst)

    # 6. -O refusal
    for prog in ("check_pairs.py", "check_cubes.py", "check_structure.py", "stress.py"):
        r = subprocess.run([sys.executable, "-B", "-O", os.path.join(HERE, prog)], capture_output=True, text=True)
        assert r.returncode != 0 and "AssertionError" in (r.stdout + r.stderr), prog
    print("6. every program refuses to run under python -O")
    print("stress: all false inputs rejected")


if __name__ == "__main__":
    main()
