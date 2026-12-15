#!/usr/bin/env python3
"""Section 2.4.5 of arXiv:2611.34855v1, integral branch ("Full root rank", the Type II code test), recomputed
from the manuscript text.  Nothing is taken from the authors' repository.

SETTING.  At root rank 18 all residuals vanish.  If every factor of the root system is A1 or an even-rank D,
the 58 vectors become integral vectors of squared norm 5 in Z^18 with odd mutual pairings (paper, prose).
Reduce each vector modulo two (its parity support has 1 or 5 points), append three ones and three zeros: the
words have weight 4 or 8, are mutually orthogonal, and generate a doubly even code that lies in a Type II
code of length 24 (Huffman-Pless, cited).  Pless and Sloane classified those codes: nine, distinguished by
their tetrad (weight-4) subcode (cited).  If O, Z are the triples of appended ones and zeros, every parity
support lies in

    B(O, Z) = { w \\ O : |w| = 4 or 8,  O subset of w,  w disjoint from Z },      w a codeword.

WHAT THIS SCRIPT DOES
  1. Builds the nine codes: the tetrad subcode from its components (d_2k, e_7, e_8), then a doubly even
     self-dual code containing it with no further weight-4 word, found by search and checked on all 4096
     words.  The Golay code is the extended cyclic code with generator x^11+x^10+x^6+x^5+x^4+x^2+1.
  2. For EVERY code and EVERY ordered pair (O, Z) of disjoint triples (24C3 * 21C3 = 2,691,920 pairs per code,
     no symmetry used) applies the paper's tests in the paper's order:
        singleton      B(O,Z) contains a one-point support (then every support contains that point and
                       e^T F e >= 58 > 26 > lambda_max(F));
        capacity       the supports do not cover all 18 positions, or 5 |B| < 58;
        two positions  two positions meet every support (frame trace >= 58 on a plane, against (4));
        trace          a prefix S of the positions ordered by incidence violates (4) for every admissible trace.
     and lists the pairs that survive.
  3. Counts the classes of pairs under a group of code automorphisms built as the paper describes it and
     compares with the table of Section 2.4.5 (562 representatives in five codes).
  4. For the surviving pairs computes an UPPER BOUND for the number of lines (paper: at most 54 in both cases,
     by a prose argument): the supports of B(O, Z) are split into components (supports meeting in three
     points), and the bound is the sum of the component bounds.  For d4^6 each component bound is an exact
     clique number over all sign patterns; for d6^4 it is the paper's counting argument, with its five finite
     ingredients checked on the 192 sign vectors of the component.  d6^4: all 32 surviving pairs are treated.
     d4^6: one of the 11,520 surviving pairs is treated; the others are images of it under verified code
     automorphisms (step 3 checks that the survivors form one class).

Exact integer arithmetic throughout.  Every check raises or is reported as FAIL; exit status 0 only if all pass.
"""
import itertools
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------- numbers typed from the manuscript TEXT
# Section 2.4.5 table: tetrad system -> (cuts, singleton, capacity, two positions, trace, left)
TABLE = {"d12^2": (66, 8, 54, 4, 0, 0), "d10e7^2": (195, 23, 162, 8, 2, 0), "d8^3": (129, 10, 108, 10, 1, 0),
         "d6^4": (138, 9, 117, 7, 4, 1), "d4^6": (34, 3, 29, 1, 0, 1)}
TABLE_TOTAL = (562, 53, 470, 30, 7, 2)
ORBIT_SUM = comb(24, 3) * comb(21, 3)          # "For each row the orbit sizes sum to C(24,3) C(21,3)."
LEFT_ORBIT_SIZE = {"d6^4": 32, "d4^6": 11520}  # "The two remaining representatives have orbit sizes 32 and 11 520"
TERMINAL_BOUND = {"d6^4": 54, "d4^6": 54}      # "The three components give at most 54 lines." / "3(8+10) = 54"
GOLAY_MAX_SUPPORTS = 9                         # "... <= 9. This gives at most 45 lines."
LINES = 58
# (4): (18 tr(DF) - 290 tr D)^2 <= 1508 (18 tr(D^2) - (tr D)^2); for D the projection on s coordinates:
#      (18 T - 290 s)^2 <= 1508 s (18 - s)

FAILS = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAILS.append(msg)
    return bool(cond)


def require(cond, msg):
    if not cond:
        raise RuntimeError("thm24_codes.py check failed: " + str(msg))


def popcount(x):
    return bin(x).count("1")


# ---------------------------------------------------------------- linear algebra over F_2 on bitmasks

def span(gens):
    """All elements of the F_2-span of the bitmask generators (as a set), and an independent basis."""
    basis = []
    words = {0}
    for g in gens:
        if g not in words:
            basis.append(g)
            words |= {w ^ g for w in words}
    return words, basis


# ---------------------------------------------------------------- component codes

def d_code(k, offset):
    """d_2k on positions offset .. offset+2k-1: pairs {2i, 2i+1}; generated by the unions of two consecutive
    pairs (so the words are the unions of an even number of pairs)."""
    pairs = [(1 << (offset + 2 * i)) | (1 << (offset + 2 * i + 1)) for i in range(k)]
    gens = [pairs[i] | pairs[i + 1] for i in range(k - 1)]
    return gens, pairs


def e7_code(offset):
    """e_7 on the seven nonzero vectors of F_2^3 (position offset + v - 1 for v = 1..7): the [7,3,4] code whose
    nonzero words are the complements of the lines {v : <a, v> = 0, v != 0}, i.e. the sets {v : <a, v> = 1}."""
    gens = []
    for a in (1, 2, 4):
        m = 0
        for v in range(1, 8):
            if popcount(a & v) & 1:
                m |= 1 << (offset + v - 1)
        gens.append(m)
    return gens


def e8_code(offset):
    """e_8: extended Hamming [8,4,4] on the points of F_2^3 (position offset + v): the affine hyperplanes and
    the all-ones word."""
    gens = [sum(1 << (offset + v) for v in range(8))]
    for a in (1, 2, 4):
        gens.append(sum(1 << (offset + v) for v in range(8) if popcount(a & v) & 1))
    return gens


# name -> list of components ("d", k) | ("e7",) | ("e8",)
SYSTEMS = {
    "d12^2": [("d", 6), ("d", 6)],
    "d10e7^2": [("d", 5), ("e7",), ("e7",)],
    "d8^3": [("d", 4), ("d", 4), ("d", 4)],
    "d6^4": [("d", 3)] * 4,
    "d4^6": [("d", 2)] * 6,
    "d24": [("d", 12)],
    "e8^3": [("e8",)] * 3,
    "d16e8": [("d", 8), ("e8",)],
}


def comp_len(c):
    return 2 * c[1] if c[0] == "d" else (7 if c[0] == "e7" else 8)


def golay():
    """Extended binary Golay code: cyclic [23,12] code with generator polynomial
    x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1, plus an overall parity bit at position 23."""
    g = (1 << 11) | (1 << 10) | (1 << 6) | (1 << 5) | (1 << 4) | (1 << 2) | 1
    gens = []
    for i in range(12):
        w = g << i
        require(w < (1 << 23), "shift left the 23 positions")
        if popcount(w) & 1:
            w |= 1 << 23
        gens.append(w)
    words, basis = span(gens)
    return words


def build_code(name):
    """Returns (set of 4096 codewords as 24-bit masks, tetrad words, component layout)."""
    if name == "g24":
        words = golay()
        layout = []
        tet = set()
    else:
        layout = []
        gens = []
        off = 0
        for c in SYSTEMS[name]:
            if c[0] == "d":
                g, _ = d_code(c[1], off)
            elif c[0] == "e7":
                g = e7_code(off)
            else:
                g = e8_code(off)
            gens += g
            layout.append((c, off))
            off += comp_len(c)
        require(off == 24, name + ": components must fill 24 positions")
        T, tb = span(gens)
        require(all(popcount(w) % 4 == 0 for w in T), name + ": tetrad subcode must be doubly even")
        tet = {w for w in T if popcount(w) == 4}
        # T^perp by solving parity checks: enumerate via a basis of the kernel
        kernel = kernel_basis(tb)
        Tperp, _ = span(kernel)
        require(len(Tperp) * len(T) == 1 << 24, name + ": dual dimension")
        # coset representatives of T in T^perp with weight 0 mod 4 and coset minimum >= 8
        Tlist = sorted(T)
        seen = set()
        good = []
        for x in sorted(Tperp):
            if x in seen:
                continue
            coset = [x ^ t for t in Tlist]
            seen.update(coset)
            if x in T:
                continue
            wts = [popcount(y) for y in coset]
            if all(wt % 4 == 0 for wt in wts) and min(wts) >= 8:
                good.append(min(coset))
        target = 4096 // len(T)
        # search a subgroup of T^perp / T of order `target`, all of whose nonzero cosets are `good`
        goodset = set(good)
        Tmin = {}

        def canon(x):
            if x not in Tmin:
                Tmin[x] = min(x ^ t for t in Tlist)
            return Tmin[x]

        best = []

        def dfs(group, start):
            if len(group) == target:
                best.append(group)
                return True
            for i in range(start, len(good)):
                g = good[i]
                if g in group:
                    continue
                new = set(group)
                okk = True
                for h in group:
                    s = canon(g ^ h)
                    if s != 0 and s not in goodset:
                        okk = False
                        break
                    new.add(s)
                if not okk:
                    continue
                # pairwise orthogonality with the group (self-orthogonal extension)
                if any(popcount(g & h) & 1 for h in group):
                    continue
                if dfs(frozenset(new), i + 1):
                    return True
            return False

        require(dfs(frozenset([0]), 0), name + ": no Type II extension of the tetrad subcode found")
        words = {t ^ g for g in best[0] for t in Tlist}
    # ---- certification on all words
    require(len(words) == 4096, name + ": code must have 2^12 words")
    require(all(popcount(w) % 4 == 0 for w in words), name + ": code must be doubly even")
    sample = sorted(words)
    wb = span(sample)[1]
    require(len(wb) == 12, name + ": code must have dimension 12")
    for a in wb:
        for b in wb:
            require(popcount(a & b) % 2 == 0, name + ": code must be self-orthogonal")
            require((a ^ b) in words, name + ": code must be closed under addition")
    require({w for w in words if popcount(w) == 4} == tet, name + ": weight-4 words must be exactly the tetrads "
            "of the stated components")
    return words, tet, layout


def kernel_basis(rows):
    """Basis (bitmasks) of {x in F_2^24 : <x, r> = 0 for all rows r}."""
    # Gaussian elimination on the row space; free columns give the kernel.
    piv = {}
    red = []
    for r in rows:
        x = r
        for p, v in piv.items():
            if (x >> p) & 1:
                x ^= v
        if x:
            p = x.bit_length() - 1
            # reduce the earlier rows
            for q in list(piv):
                if (piv[q] >> p) & 1:
                    piv[q] ^= x
            piv[p] = x
    basis = []
    free = [c for c in range(24) if c not in piv]
    for f in free:
        x = 1 << f
        for p, v in piv.items():
            if (v >> f) & 1:
                x |= 1 << p
        basis.append(x)
    for b in basis:
        for r in rows:
            require(popcount(b & r) % 2 == 0, "kernel vector is not orthogonal")
    return basis


# ---------------------------------------------------------------- the tests of Section 2.4.5

def supports(wordsO, zmask, omask):
    """B(O, Z) as a list of 18-position masks (positions keep their 24-coordinate indices)."""
    return [w ^ omask for w in wordsO if not (w & zmask)]


def trace_violates(B, positions, order_desc):
    """Paper: 'order positions by their number of incident supports and use each prefix S.  The sum of the
    smallest 58 of the numbers |B cap S|, taking each B five times, bounds the actual trace from below; the
    largest 58 bound it from above.'  Returns True if for some prefix S the interval [low, high] of possible
    traces T misses the interval allowed by (4):  (18 T - 290 s)^2 <= 1508 s (18 - s)."""
    inc = {p: sum(1 for b in B if (b >> p) & 1) for p in positions}
    order = sorted(positions, key=lambda p: (-inc[p], p) if order_desc else (inc[p], p))
    smask = 0
    for s, p in enumerate(order, start=1):
        smask |= 1 << p
        vals = sorted(popcount(b & smask) for b in B)
        mult = []
        for v in vals:
            mult.extend([v] * 5)
        if len(mult) < LINES:
            return True
        low = sum(mult[:LINES])
        high = sum(mult[-LINES:])
        rhs = 1508 * s * (18 - s)
        # exists integer T in [low, high] with (18T - 290 s)^2 <= rhs ?
        ok = False
        # the quadratic is convex in T: check the integer points nearest to 290 s / 18 inside [low, high]
        t0 = (290 * s) // 18
        for T in {low, high, min(max(t0, low), high), min(max(t0 + 1, low), high)}:
            if (18 * T - 290 * s) ** 2 <= rhs:
                ok = True
                break
        if not ok:
            return True
    return False


def classify(B, positions):
    """Outcome of the paper's tests, in the paper's order, for one family B of supports."""
    if any(popcount(b) == 1 for b in B):
        return "singleton"
    union = 0
    for b in B:
        union |= b
    if popcount(union) != 18 or 5 * len(B) < LINES:
        return "capacity"
    for i, p in enumerate(positions):
        hit_p = [b for b in B if not (b >> p) & 1]
        if not hit_p:
            return "two positions"
        # q must lie in every support that misses p
        common = hit_p[0]
        for b in hit_p[1:]:
            common &= b
            if not common:
                break
        if common & ~(1 << p):
            return "two positions"
    if trace_violates(B, positions, True) or trace_violates(B, positions, False):
        return "trace"
    return "left"


def scan_code(name):
    """All ordered pairs (O, Z) for one code, no symmetry.  Returns the number of pairs per outcome, the
    surviving pairs, the maximal number of supports over all pairs and, for the five codes of the paper's
    table, the class counts of orbit_table()."""
    words, tet, layout = build_code(name)
    light = [w for w in words if popcount(w) in (4, 8)]
    counts = {"singleton": 0, "capacity": 0, "two positions": 0, "trace": 0, "left": 0}
    left = []
    max_supports = 0
    all_pos = list(range(24))
    outcome = {}
    keep = name in TABLE
    for O in itertools.combinations(all_pos, 3):
        om = (1 << O[0]) | (1 << O[1]) | (1 << O[2])
        wO = [w for w in light if (w & om) == om]
        rest = [p for p in all_pos if p not in O]
        for Z in itertools.combinations(rest, 3):
            zm = (1 << Z[0]) | (1 << Z[1]) | (1 << Z[2])
            B = supports(wO, zm, om)
            if len(B) > max_supports:
                max_supports = len(B)
            res = classify(B, [p for p in rest if p not in Z])
            counts[res] += 1
            if keep:
                outcome[om | (zm << 24)] = res
            if res == "left":
                left.append((O, Z))
    table = orbit_table(name, outcome, layout, words) if keep else None
    return name, counts, left, max_supports, table


# ---------------------------------------------------------------- symmetry classes (for the comparison with the table)

def perm_apply(perm, mask):
    out = 0
    while mask:
        p = (mask & -mask).bit_length() - 1
        mask &= mask - 1
        out |= 1 << perm[p]
    return out


def preserves(perm, basis, words):
    return all(perm_apply(perm, b) in words for b in basis)


def component_generators(layout):
    """Generators (permutations of 0..23) of the groups the paper names: for d_2k 'permute the k coordinate
    pairs and switch any even number of pairs'; for e_7 'invertible linear maps on the seven nonzero vectors
    of F_2^3'; e_8 does not occur in the five codes of the table."""
    gens = []
    ident = list(range(24))
    for (c, off) in layout:
        if c[0] == "d":
            k = c[1]
            for i in range(k - 1):                      # transposition of the pairs i, i+1
                p = ident[:]
                p[off + 2 * i], p[off + 2 * i + 2] = off + 2 * i + 2, off + 2 * i
                p[off + 2 * i + 1], p[off + 2 * i + 3] = off + 2 * i + 3, off + 2 * i + 1
                gens.append(p)
            for i in range(k - 1):                      # switch the pairs i and i+1 simultaneously
                p = ident[:]
                p[off + 2 * i], p[off + 2 * i + 1] = off + 2 * i + 1, off + 2 * i
                p[off + 2 * i + 2], p[off + 2 * i + 3] = off + 2 * i + 3, off + 2 * i + 2
                gens.append(p)
        elif c[0] == "e7":
            # GL(3,2) is generated by the elementary maps v -> v + (bit j of v) e_i
            for i in range(3):
                for j in range(3):
                    if i == j:
                        continue
                    p = ident[:]
                    for v in range(1, 8):
                        v2 = v ^ ((1 << i) if (v >> j) & 1 else 0)
                        p[off + v - 1] = off + v2 - 1
                    gens.append(p)
    return gens


def interchange_generators(layout, words, basis):
    """For every two components of the same kind: one coordinate permutation exchanging them that preserves
    the code, searched in a stated finite family: the exchange of the two blocks, composed (for d-blocks)
    with a pair permutation and pair switches inside one of them, and with single pair switches inside the
    other d-blocks.  The search is untrusted; every permutation returned is verified on a basis of the code
    by the caller's `preserves` test below."""
    gens = []
    ident = list(range(24))
    n = len(layout)
    for i in range(n):
        for j in range(i + 1, n):
            if layout[i][0] != layout[j][0]:
                continue
            (c, oi), (_, oj) = layout[i], layout[j]
            L = comp_len(c)
            base = ident[:]
            for t in range(L):
                base[oi + t] = oj + t
                base[oj + t] = oi + t
            cands = [base]
            if c[0] == "d" and c[1] >= 3:
                k = c[1]
                for sw in itertools.product((0, 1), repeat=k):
                    for pp in itertools.permutations(range(k)):
                        q = [0] * L
                        for a in range(k):
                            x, y = 2 * pp[a], 2 * pp[a] + 1
                            if sw[a]:
                                x, y = y, x
                            q[2 * a], q[2 * a + 1] = x, y
                        pcand = base[:]
                        for t in range(L):
                            pcand[oi + t] = oj + q[t]
                        cands.append(pcand)
                        if len(cands) > 4000:
                            break
                    if len(cands) > 4000:
                        break
            others = [x for x in range(n) if x not in (i, j) and layout[x][0][0] == "d"]
            found = None
            for pcand in cands:
                if sorted(pcand) == ident and preserves(pcand, basis, words):
                    found = pcand
                    break
            if found is None and others:
                for pcand in cands:
                    for r in range(1, len(others) + 1):
                        for sub in itertools.combinations(others, r):
                            p2 = pcand[:]
                            for x in sub:
                                ox = layout[x][1]
                                p2[ox], p2[ox + 1] = ox + 1, ox
                            if sorted(p2) == ident and preserves(p2, basis, words):
                                found = p2
                                break
                        if found is not None:
                            break
                    if found is not None:
                        break
            if found is not None:
                gens.append(found)
    return gens


def search_block_automorphisms(layout, words, basis, count, seed):
    """UNTRUSTED randomised depth-first search for code automorphisms that permute blocks of four points
    (used for d4^6, where exchanging two components needs arbitrary bijections inside the blocks).  A partial
    assignment is kept only while the image of every basis word, restricted to the assigned target blocks,
    lies in the projection of the code onto those blocks.  The caller verifies every result."""
    import random
    rng = random.Random(seed)
    n = len(layout)
    if not all(c == ("d", 2) for c, _ in layout):
        return []
    offs = [o for _, o in layout]
    locals4 = list(itertools.permutations(range(4)))
    proj_cache = {}

    def proj(mask):
        if mask not in proj_cache:
            proj_cache[mask] = {w & mask for w in words}
        return proj_cache[mask]

    out = []
    ident = list(range(24))
    for _ in range(count):
        perm = [None] * 24

        def rec(b, used, tmask):
            if b == n:
                return True
            targets = [t for t in range(n) if t not in used]
            rng.shuffle(targets)
            for t in targets:
                loc = locals4[:]
                rng.shuffle(loc)
                for q in loc:
                    for x in range(4):
                        perm[offs[b] + x] = offs[t] + q[x]
                    tm = tmask | (15 << offs[t])
                    src = 0
                    for bb in range(b + 1):
                        src |= 15 << offs[bb]
                    pj = proj(tm)
                    ok = True
                    for w in basis:
                        img = 0
                        ww = w & src
                        while ww:
                            pos = (ww & -ww).bit_length() - 1
                            ww &= ww - 1
                            img |= 1 << perm[pos]
                        if img not in pj:
                            ok = False
                            break
                    if ok and rec(b + 1, used | {t}, tm):
                        return True
            for x in range(4):
                perm[offs[b] + x] = None
            return False

        if rec(0, frozenset(), 0) and sorted(perm) == ident and perm != ident and perm not in out:
            out.append(perm[:])
    return out


def orbit_table(name, outcome, layout, words):
    """Classes of the 2,691,920 ordered pairs (O, Z) under the group generated by the paper's component
    operations and the verified component exchanges; returns the number of classes per outcome.
    `outcome` maps the packed pair O | Z << 24 to its test outcome."""
    wset = set(words)
    basis = span(sorted(words))[1]
    gens = component_generators(layout)
    for g in gens:
        require(sorted(g) == list(range(24)) and preserves(g, basis, wset),
                name + ": a component operation named by the paper does not preserve the code")
    ex = interchange_generators(layout, wset, basis) + search_block_automorphisms(layout, wset, basis, 12, 20261128)
    for g in ex:
        require(sorted(g) == list(range(24)) and preserves(g, basis, wset),
                name + ": a searched permutation does not preserve the code")
    gens = gens + ex
    keys = list(outcome)
    index = {k: i for i, k in enumerate(keys)}
    require(len(keys) == ORBIT_SUM, name + ": outcome table must cover all pairs")
    parent = list(range(len(keys)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    m24 = (1 << 24) - 1
    for g in gens:
        cache = {}
        for k, i in index.items():
            om, zm = k & m24, k >> 24
            o2 = cache.get(om)
            if o2 is None:
                o2 = cache[om] = perm_apply(g, om)
            z2 = cache.get(zm)
            if z2 is None:
                z2 = cache[zm] = perm_apply(g, zm)
            j = index[o2 | (z2 << 24)]
            a, b = find(i), find(j)
            if a != b:
                parent[a] = b
    classes = {}
    for k, i in index.items():
        classes.setdefault(find(i), []).append(k)
    per = {"singleton": 0, "capacity": 0, "two positions": 0, "trace": 0, "left": 0}
    left_sizes = []
    for members in classes.values():
        outs = {outcome[k] for k in members}
        require(len(outs) == 1, name + ": the test outcome is not constant on a symmetry class")
        o = outs.pop()
        per[o] += 1
        if o == "left":
            left_sizes.append(len(members))
    return len(classes), per, sorted(left_sizes), len(ex)


# ---------------------------------------------------------------- the surviving pairs: upper bound for the lines

def sign_vectors(B):
    """All vectors with entries +-1 on a support of B, one per antipodal pair (first support point positive),
    as dicts position -> sign; and the adjacency 'inner product is +-1' as bitmasks."""
    vecs = []
    for b in B:
        pos = [p for p in range(24) if (b >> p) & 1]
        require(len(pos) == 5, "support must have five points")
        for signs in itertools.product((1, -1), repeat=4):
            v = {pos[0]: 1}
            for p, sg in zip(pos[1:], signs):
                v[p] = sg
            vecs.append(v)
    n = len(vecs)
    adj = [0] * n
    for i in range(n):
        vi = vecs[i]
        for j in range(i + 1, n):
            ip = sum(vi[p] * vecs[j].get(p, 0) for p in vi)
            if ip in (1, -1):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    return vecs, adj


def clique_number(adj, mask):
    best = 0

    def expand(P, size):
        nonlocal best
        order = []
        colour = 0
        U = P
        while U:
            colour += 1
            Q = U
            while Q:
                v = (Q & -Q).bit_length() - 1
                Q &= ~(1 << v)
                Q &= ~adj[v]
                U &= ~(1 << v)
                order.append((v, colour))
        for v, c in reversed(order):
            if size + c <= best:
                return
            newP = P & adj[v]
            if newP:
                expand(newP, size + 1)
            elif size + 1 > best:
                best = size + 1
            P &= ~(1 << v)

    if mask:
        expand(mask, 0)
    return best


def d6_component_bound(B):
    """Line capacity of one component of the d6^4 case, by the paper's counting argument with every finite
    ingredient checked on the actual 192 sign vectors.

    Paper: 'the supports are the union of a star of K4 (three edge coordinates) and one of three disjoint pairs
    of coordinates.  Orient a vector to be positive on the first coordinate of its pair.  Its pair and its sign
    on the second coordinate determine one of six groups. ... a group has size at most four.  Across all groups
    there are only sixteen signed stars up to negation.  Two different groups cannot reuse such a star ...
    A group using both signs of one star has size exactly two.  If h groups do so, the component has at most
    min(16 + h, 24 - 2h) <= 18 points.'

    Checked here (F1-F5), then the bound is the exact maximum of min(16 + h, 24 - 2h) over h = 0..6:
      structure  12 supports; the coordinates lying in exactly four supports form three disjoint pairs, each
                 support contains exactly one of them; the other three coordinates of a support are its star;
      F1  every group (32 vectors) has clique number at most 4;
      F2  there are exactly 16 signed stars up to negation;
      F3  two adjacent vectors of different groups never have the same signed star up to negation;
      F4  two vectors of one group with the same signed star up to negation are adjacent and have no common
          neighbour inside the group;
      F5  inside a group each signed star up to negation occurs exactly twice.
    Counting: let h groups contain both signs of some star; by F4 each has exactly two vectors and uses one
    class; any other group has at most 4 vectors (F1) with distinct classes (F5); different groups use
    different classes (F3).  So (lines) - h <= 16 and (lines) <= 2h + 4(6 - h)."""
    require(len(B) == 12, "d6^4 component must have 12 supports")
    union = 0
    for b in B:
        union |= b
    cnt = {p: sum(1 for b in B if (b >> p) & 1) for p in range(24) if (union >> p) & 1}
    pair_pts = sorted(p for p, c in cnt.items() if c == 4)
    require(len(pair_pts) == 6, "expected six pair coordinates")
    pairs = []
    for b in B:
        pp = tuple(p for p in pair_pts if (b >> p) & 1)
        require(len(pp) == 2, "a support must contain exactly two pair coordinates")
        if pp not in pairs:
            pairs.append(pp)
    require(len(pairs) == 3 and len({p for pp in pairs for p in pp}) == 6, "expected three disjoint pairs")
    vecs = []
    for b in B:
        pp = [q for q in pairs if (b >> q[0]) & 1][0]
        star = tuple(p for p in range(24) if (b >> p) & 1 and p not in pp)
        require(len(star) == 3, "star must have three coordinates")
        for s2 in (1, -1):
            for ss in itertools.product((1, -1), repeat=3):
                v = {pp[0]: 1, pp[1]: s2}
                for p, sg in zip(star, ss):
                    v[p] = sg
                vecs.append((v, (pp, s2), star, ss))
    n = len(vecs)
    require(n == 192, "expected 192 oriented vectors")
    adj = [0] * n
    for i in range(n):
        vi = vecs[i][0]
        for j in range(i + 1, n):
            ip = sum(vi[p] * vecs[j][0].get(p, 0) for p in vi)
            if ip in (1, -1):
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    def cls(i):
        star, ss = vecs[i][2], vecs[i][3]
        a = tuple(zip(star, ss))
        b = tuple(zip(star, tuple(-x for x in ss)))
        return min(a, b)

    groups = {}
    for i in range(n):
        groups.setdefault(vecs[i][1], []).append(i)
    require(len(groups) == 6 and all(len(g) == 32 for g in groups.values()), "expected six groups of 32")
    for g in groups.values():                                              # F1
        require(clique_number(adj, sum(1 << i for i in g)) <= 4, "F1 fails: a group has a clique of size 5")
    classes = {cls(i) for i in range(n)}
    require(len(classes) == 16, "F2 fails: expected 16 signed stars up to negation")
    for i in range(n):                                                     # F3
        for j in range(i + 1, n):
            if (adj[i] >> j) & 1 and vecs[i][1] != vecs[j][1]:
                require(cls(i) != cls(j), "F3 fails: two groups reuse a signed star")
    for g in groups.values():                                              # F4, F5
        gm = sum(1 << i for i in g)
        byc = {}
        for i in g:
            byc.setdefault(cls(i), []).append(i)
        require(all(len(v) == 2 for v in byc.values()), "F5 fails")
        for i, j in byc.values():
            require((adj[i] >> j) & 1, "F4 fails: the two signs of a star are not adjacent")
            require(adj[i] & adj[j] & gm == 0, "F4 fails: a doubled star has a common neighbour in its group")
    return max(min(16 + h, 24 - 2 * h) for h in range(0, 7))


def terminal(name, pair):
    """Upper bound for the number of lines whose parity supports lie in B(O, Z), for a surviving pair."""
    words, tet, layout = build_code(name)
    O, Z = pair
    om = sum(1 << p for p in O)
    zm = sum(1 << p for p in Z)
    light = [w for w in words if popcount(w) in (4, 8) and (w & om) == om]
    B = supports(light, zm, om)
    # the paper's decomposition: join two supports when they meet in three coordinates.  A set of lines
    # restricted to the supports of one component is a clique there, so the sum of the component bounds is a
    # bound for the whole (conditions between components are simply dropped).
    n = len(B)
    comp = list(range(n))

    def find(x):
        while comp[x] != x:
            x = comp[x]
        return x

    for i in range(n):
        for j in range(i + 1, n):
            if popcount(B[i] & B[j]) == 3:
                a, b = find(i), find(j)
                if a != b:
                    comp[a] = b
    groups = {}
    for i in range(n):
        groups.setdefault(find(i), []).append(B[i])
    parts = []
    for g in groups.values():
        if name == "d6^4":
            parts.append((len(g), d6_component_bound(g), "counting argument, ingredients checked"))
        else:
            vecs, adj = sign_vectors(g)
            parts.append((len(g), clique_number(adj, (1 << len(vecs)) - 1), "exact clique number"))
    parts.sort()
    return name, n, parts, sum(p[1] for p in parts)


def five_set_capacity():
    """'each five-set contributes at most five lines': exact maximum over the 16 sign patterns on five points."""
    vecs, adj = sign_vectors([0b11111])
    return clique_number(adj, (1 << len(vecs)) - 1), len(vecs)


# ---------------------------------------------------------------- main

def main():
    t0 = time.time()
    names = ["g24", "d24", "e8^3", "d16e8", "d12^2", "d10e7^2", "d8^3", "d6^4", "d4^6"]
    workers = int(os.environ.get("D18_WORKERS", min(9, os.cpu_count() or 1)))
    with ProcessPoolExecutor(max_workers=max(1, workers)) as ex:
        results = list(ex.map(scan_code, names))
    print(f"(nine codes scanned after {time.time() - t0:.0f}s)\n", flush=True)
    b5, n5 = five_set_capacity()
    check(b5 == 5 and n5 == 16, f"a five-point support carries at most {b5} lines (exact maximum over the 16 sign "
                                f"patterns up to negation; paper: 'each five-set contributes at most five lines')")
    by = {r[0]: r for r in results}
    print("=== all ordered pairs (O, Z), no symmetry ===", flush=True)
    for name in names:
        _, counts, left, mx, table = by[name]
        total = sum(counts.values())
        check(total == ORBIT_SUM,
              f"{name}: certified Type II code; {total} ordered pairs (O, Z) tested = C(24,3) C(21,3) = {ORBIT_SUM}; "
              f"singleton {counts['singleton']}, capacity {counts['capacity']}, two positions "
              f"{counts['two positions']}, trace {counts['trace']}, left {counts['left']}")
        if name in LEFT_ORBIT_SIZE:
            check(len(left) == LEFT_ORBIT_SIZE[name] == counts["left"],
                  f"{name}: {len(left)} pairs survive the four tests (paper: one representative left, orbit size "
                  f"{LEFT_ORBIT_SIZE[name]})")
        else:
            check(len(left) == 0 == counts["left"], f"{name}: no pair (O, Z) survives the four tests")
        if name == "g24":
            check(mx == GOLAY_MAX_SUPPORTS, f"g24: at most {mx} supports for any (O, Z) (paper: <= 9, hence at most 45 lines)")
    print(flush=True)
    print("=== classes under the paper's coordinate permutations (table of Section 2.4.5) ===", flush=True)
    tot = [0] * 6
    for name in TABLE:
        ncls, per, left_sizes, nex = by[name][4]
        row = (ncls, per["singleton"], per["capacity"], per["two positions"], per["trace"], per["left"])
        tot = [a + b for a, b in zip(tot, row)]
        check(row == TABLE[name],
              f"{name}: classes (cuts, singleton, capacity, two positions, trace, left) = {row} "
              f"(paper: {TABLE[name]}); {nex} verified component exchange(s)")
        if name in LEFT_ORBIT_SIZE:
            check(left_sizes == [LEFT_ORBIT_SIZE[name]],
                  f"{name}: the surviving pairs form one class of size {left_sizes} (paper: {LEFT_ORBIT_SIZE[name]})")
    check(tuple(tot) == TABLE_TOTAL, f"table totals {tuple(tot)} (paper: {TABLE_TOTAL})")
    print(flush=True)
    print("=== the two surviving cases: upper bound for the number of lines ===", flush=True)
    for name in LEFT_ORBIT_SIZE:
        left = by[name][2]
        if not left:
            check(False, f"{name}: no surviving pair to test")
            continue
        # d6^4: every surviving pair; d4^6: one pair (the 11,520 survivors form one class under verified code
        # automorphisms, checked above, and an automorphism carries supports to supports)
        pairs = left if name == "d6^4" else left[:1]
        outs = [terminal(name, pr) for pr in pairs]
        _, n, parts, total = outs[0]
        check(all(o[3] == TERMINAL_BOUND[name] for o in outs) and TERMINAL_BOUND[name] < LINES,
              f"{name}: {len(outs)} surviving pair(s) treated; {n} supports; components (supports, line bound, "
              f"method) {parts}; sum of the component bounds {total} for each (paper: at most "
              f"{TERMINAL_BOUND[name]}) < {LINES}")
    print(flush=True)
    print(f"runtime {time.time() - t0:.0f}s", flush=True)
    if FAILS:
        print(f"{len(FAILS)} CHECK(S) FAILED:", flush=True)
        for m in FAILS:
            print("  FAIL " + m, flush=True)
        sys.exit(1)
    print("SECTION 2.4.5 INTEGRAL BRANCH (TYPE II CODES) CHECKS PASSED", flush=True)


if __name__ == "__main__":
    main()
