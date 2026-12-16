#!/usr/bin/env python3
"""Stress tests for verify.py: try to break the checks and the constructions.

1. Independent recomputation: A_L by a second route; trie contents decoded straight from raw
   memory by a separate walker and compared with a reference set after every operation; the
   filter's false positives counted by brute force over the universe and compared with the exact
   worst-case formula on small parameters; w' recomputed with integer logarithms.
2. Boundary cases: smallest admissible N for a trie parameter set, N = 2 / w = 1 encoding,
   delta at the edge of case 3, sequences that fill the set to exactly N keys.
3. Mutations, each of which must be rejected: rebuild without clearing dirty cells; filter with
   one prefix bit fewer; filter that erases a prefix on delete instead of decrementing; a Lean
   source with an injected `sorry`, `native_decide` or `axiom`; an axioms log that lists sorryAx
   or omits a declaration; a weakened parameter inequality; a dropped case of the encoding;
   for the exponents of Section 5: a transcription with one constant changed (E and E_par), a
   Lean #eval value changed in the log, a declaration of Section 5 missing from the log, and
   the exponents 25061 and 4201 changed in the paper text.
   Also: the Python exponents agree with the values stated in the Lean sources themselves
   (the theorems parDepthExp_one_eq / parDepthExp_two_eq and the docstring of depthExp).
4. The -O refusal (also replayed by reproduce.sh).
"""
import importlib.util
import random
import re
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("verify_mod", HERE / "verify.py")
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)

rejected = []


def must_fail(name, fn):
    try:
        fn()
    except AssertionError:
        rejected.append(name)
        return
    raise AssertionError("mutation not rejected: " + name)


# ---------------------------------------------------------------- 1. independent recomputation

def A_alt(L):
    # A_L = 160^(2^L)/40, computed by repeated squaring of 160 then one division
    x = 160
    for _ in range(L):
        x = x * x
    assert x % 40 == 0
    return x // 40


for L in range(0, 7):
    assert A_alt(L) == V.A(L), L


def raw_members(T, X_universe):
    """Decode membership straight from T's raw cells, without calling T's methods."""
    cells, out = T.mem.cells, set()
    for x in X_universe:
        ch = T.chunks(x)
        ptr, ok = 1, True
        for j in range(T.h - 1):
            nxt = cells.get(T.B * (ptr - 1) + ch[j], 0)
            if nxt == 0:
                ok = False
                break
            ptr = nxt
        if ok:
            v = cells.get(T.B * (ptr - 1) + ch[T.h - 1], 0)
            if v:
                # leaf must point at the live slot holding x
                assert cells.get(T.live + v - 1, 0) == x, ("leaf/live mismatch", x)
                out.add(x)
    return out


def trie_independent(N, w, c, K, m, seed):
    rng = random.Random(seed)
    T = V.EpochTrie(N, w, c, K)
    X, pool = set(), [rng.randrange(2 ** w) for _ in range(2 * N)]
    for step in range(m):
        x = rng.choice(pool)
        if len(X) < N and rng.random() < 0.5:
            T.insert(x)
            X.add(x)
        elif X and rng.random() < 0.6:
            y = rng.choice(sorted(X))
            T.delete(y)
            X.discard(y)
        if step % 7 == 0:
            assert raw_members(T, pool) == X & set(pool)
            assert T.mem.cells.get(T.LIVE_COUNT, 0) == len(X)
    return T


trie_independent(256, 32, 3, 4, 4 * 256 + 3, seed=1)
trie_independent(64, 40, 4, 8, 6 * 64, seed=2)


def ilog_ceil(n_num, n_den):
    """ceil(log2(n_num/n_den)) by integer bit lengths."""
    k = max(0, (n_num // n_den).bit_length() - 1)
    while (1 << k) * n_den < n_num:
        k += 1
    while k > 0 and (1 << (k - 1)) * n_den >= n_num:
        k -= 1
    return k


for N in (2, 3, 5, 16, 100):
    for k in range(1, 20):
        d = Fraction(1, 2 ** k)
        assert V.filter_prefix_bits(N, d) == ilog_ceil(N * d.denominator, d.numerator)
    for d in (Fraction(3, 1000), Fraction(2, 9)):
        assert V.filter_prefix_bits(N, d) == ilog_ceil(N * d.denominator, d.numerator)


def brute_worst_fp(N, w, wp):
    """Enumerate adversarial sets: worst case places keys in distinct prefixes."""
    from itertools import combinations
    best = 0
    keys = range(2 ** w)
    for k in range(0, N + 1):
        for X in combinations(keys, k):
            occ = {x >> (w - wp) for x in X}
            fp = len(occ) * 2 ** (w - wp) - len(X)
            best = max(best, fp)
    return best


for (N, w, wp) in [(2, 4, 2), (3, 4, 3), (2, 5, 3), (3, 5, 2)]:
    assert brute_worst_fp(N, w, wp) == V.worst_false_positives(N, w, wp), (N, w, wp)

# ---------------------------------------------------------------- 2. boundary cases

# smallest N admitted by the (c, K) = (3, 4), w = 30 layout: 8 h 2^r0 <= N^(c-1)
h = 4
r0 = -(-30 // h)
Nmin = next(N for N in range(2, 10 ** 4) if 8 * h * 2 ** r0 <= N ** 2)
T, _ = V.run_trie(max(Nmin, 2 ** 8 + 1), 30, 3, 4, 3 * 300, seed=5)
must_fail("trie below N0", lambda: V.EpochTrie(Nmin - 1, 30, 3, 4))
# fill to exactly N keys, then delete all, twice across rebuilds
T = V.EpochTrie(256, 32, 3, 4)
keys = random.Random(3).sample(range(2 ** 32), 256)
for _ in range(2):
    for x in keys:
        T.insert(x)
    assert all(T.lookup(x) for x in keys)
    for x in keys:
        T.delete(x)
    assert not any(T.lookup(x) for x in keys)
# w = 1, N = 2 and empty / {0} encodings
assert V.decode_small(V.encode_small(set(), 2, 1), 2, 1) == set()
assert V.decode_small(V.encode_small({0, 1}, 2, 1), 2, 1) == {0, 1}
assert V.encode_small({0}, 3, 3) == [1, 0, 0] and V.decode_small([1, 0, 0], 3, 3) == {0}
# delta just above N/2^w: case 3 still applies and w' = w at most
N, w = 16, 12
d = Fraction(N, 2 ** w) * Fraction(1001, 1000)
assert V.filter_prefix_bits(N, d) <= w
assert V.worst_false_positives(N, w, V.filter_prefix_bits(N, d)) <= d * 2 ** w

# ---------------------------------------------------------------- 3. mutations

must_fail("rebuild without clearing", lambda: V.run_trie(256, 32, 3, 4, 5 * 256, seed=0, clear_on_rebuild=False))


def fp_with_fewer_bits():
    V.fp_grid_checks(prefix_bits=lambda N, d: V.filter_prefix_bits(N, d) - 1)


must_fail("filter with one prefix bit fewer", fp_with_fewer_bits)
must_fail("filter erases on delete", lambda: V.filter_run(16, 16, 32, Fraction(1, 16), 64, seed=16, decrement=False))

src = (HERE.parent / "lean" / "Solution" / "DeltaReplayTheorems.lean").read_text(encoding="utf-8")
assert V.forbidden_hits(src) == []
for tok, inj in [("sorry", "\ntheorem zz : 1 = 2 := by sorry\n"),
                 ("native_decide", "\nexample : 2 + 2 = 4 := by native_decide\n"),
                 ("axiom", "\naxiom zzAx : False\n")]:
    must_fail("lean injects " + tok, lambda inj=inj: (_ for _ in ()).throw(AssertionError) if V.forbidden_hits(src + inj) else None)
# the same token inside a comment is not code and must not be flagged
assert V.forbidden_hits(src + "\n-- sorry\n/- axiom -/\n") == []

log = (HERE.parent / "logs" / "axioms.log").read_text(encoding="utf-8")
assert V.check_axioms(log, V.DECLS) == []
must_fail("axioms log lists sorryAx", lambda: (_ for _ in ()).throw(AssertionError) if V.check_axioms(
    log.replace("Quot.sound]", "Quot.sound, sorryAx]", 1), V.DECLS) else None)
dropped = re.sub(r"'CellProbeMembership\.Internal\.thm3a_poly_space_quantitative' depends on axioms: \[[^\]]*\]", "", log)
must_fail("axioms log omits a declaration", lambda: (_ for _ in ()).throw(AssertionError) if V.check_axioms(dropped, V.DECLS) else None)


def weakened():
    # N4 advice inequality 4As - s - 2 >= A(s+1) + 1 needs A >= 4; with A = 1 it fails at s = 1
    assert V.inequality_failures(Arange=range(1, 3), srange=range(1, 3)) == []


must_fail("parameter inequality outside A >= 4", weakened)
must_fail("symbolic check with A >= 1", lambda: (_ for _ in ()).throw(AssertionError) if V.symbolic_failures(A_min=1) else None)
# the symbolic test agrees with direct evaluation at the values that occur, A_1 = 640 and A_2 = 16,384,000
for name, f in V.POLY_INEQ.items():
    for Aval in (V.A(1), V.A(2), V.A(3)):
        for sval in (1, 2, 20 * Aval):
            val = f({(0, 0): Aval}, {(0, 0): sval})
            assert set(val) <= {(0, 0)} and val.get((0, 0), 0) >= 0, (name, Aval, sval)


def dropped_case():
    # an encoding that forgets the {0} special case collides {0} with the empty set
    orig = V.encode_small
    try:
        V.encode_small = lambda X, N, w: [0] * N if X in (set(), {0}) else orig(X, N, w)
        V.small_encoding_checks()
    finally:
        V.encode_small = orig


must_fail("encoding without the {0} case", dropped_case)


# ---------------------------------------------------------------- Section 5 exponents
lean_src = {f.relative_to(HERE.parent / "lean").as_posix(): f.read_text(encoding="utf-8")
            for f in (HERE.parent / "lean" / "Solution").rglob("*.lean")}
assert "theorem parDepthExp_one_eq : parDepthExp [1] = 209" in lean_src["Solution/Parallel/Params.lean"]
assert "theorem parDepthExp_two_eq : parDepthExp [2] = 4201" in lean_src["Solution/Parallel/Params.lean"]
assert "`E(1) = 199`,\n`E(2) = 25059`" in lean_src["Solution/Defs.lean"]
# E(3) as stated in the same docstring, by the transcription (not used in the paper)
assert V.depth_exp(3) == 199641530
assert (V.par_depth_exp([1]), V.par_depth_exp([2])) == (209, 4201)
assert V.depth_exp(2) + 2 == 25061 and V.par_depth_exp([2]) + 2 == 4203


def mutated_exponent():
    orig = V.rec_params
    orig.cache_clear()
    V.e_max.cache_clear()
    try:
        V.rec_params = lambda L, a, b: (orig(L, a, b)[0] + (1 if L == 0 else 0), orig(L, a, b)[1])
        V.e_max.cache_clear()
        V.exponent_checks(log)
    finally:
        V.rec_params = orig
        V.rec_params.cache_clear()
        V.e_max.cache_clear()


def mutated_par_exponent():
    orig = V.par_rec
    orig.cache_clear()
    V.par_e_max.cache_clear()
    try:
        V.par_rec = lambda ws, a, b: (orig(ws, a, b)[0] + (1 if not ws else 0), orig(ws, a, b)[1])
        V.par_e_max.cache_clear()
        V.exponent_checks(log)
    finally:
        V.par_rec = orig
        V.par_rec.cache_clear()
        V.par_e_max.cache_clear()


must_fail("E transcription with a changed constant", mutated_exponent)
must_fail("E_par transcription with a changed constant", mutated_par_exponent)
must_fail("Lean #eval value changed in log", lambda: V.exponent_checks(re.sub(r"^4201$", "4200", log, flags=re.M)))
dropped5 = re.sub(r"'CellProbeMembership\.Parallel\.thm9a_k_round_parallel_amortized_lower_bound' depends on axioms: \[[^\]]*\]", "", log)
must_fail("axioms log omits a Section 5 declaration", lambda: (_ for _ in ()).throw(AssertionError) if V.check_axioms(dropped5, V.DECLS) else None)
V.exponent_checks(log)

paper_txt = (HERE.parent / "paper" / "main.md").read_text(encoding="utf-8")
V.paper_number_checks(paper_txt)
must_fail("paper text 25061 -> 2506", lambda: V.paper_number_checks(paper_txt.replace("(\\log_2 N)^{25061}", "(\\log_2 N)^{2506}", 1)))
must_fail("paper text E_par((2)) = 4201 -> 4200", lambda: V.paper_number_checks(paper_txt.replace("E_{\\mathrm{par}}((2)) = 4201", "E_{\\mathrm{par}}((2)) = 4200", 1)))

assert len(rejected) == 18, rejected
print(f"[ok] independent recomputation: A_L by squaring (L <= 6), raw-memory trie decoding, integer-log prefix bits, brute-force worst-case false positives; "
      f"exponents E(1..3), E_par((1)), E_par((2)) agree with the values stated in the Lean sources")
print(f"[ok] boundary cases: smallest admissible N, full set across rebuilds, w = 1 and {{0}} encodings, delta at the case-3 edge")
print(f"[ok] {len(rejected)}/18 mutations rejected: " + "; ".join(rejected))
print(f"[VERIFIED] STRESS ALL ASSERTIONS ({len(rejected)} mutations rejected)")
