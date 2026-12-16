#!/usr/bin/env python3
"""Exact checks for "Deterministic dynamic dictionaries in polynomial space".

What this script checks (every line marked [ok] comes from an assert that can fail):
  A. Lean sources (../lean): no sorry/admit/axiom/native_decide/implemented_by/unsafe/extern/opaque
     tokens; each of the 89 declarations named in DECLS (fully qualified) is stated in the sources and listed in
     VerifyAxioms.lean; ../logs/axioms.log reports only propext, Classical.choice, Quot.sound for
     each of them. (Lean itself is run by reproduce.sh, not by this script.)
  B. Finite parameter inequalities used in the paper's prose proofs, in exact integer/rational
     arithmetic over the stated ranges (closed form of A_L, counting bounds of Lemma 5,
     exponent bookkeeping of Theorem 6).
  C. Executable cell-probe simulations of two upper-bound constructions:
     C1. the epoch-rebuilt trie of Theorem 3(c) (case c*log2 N < w <= K*log2 N), run on random
         sequences with insertions, deletions and lookups against a reference set; asserts
         correctness after every operation, the space bound floor(N^c), no pool or log overflow,
         and an explicit amortized probe bound;
     C2. the count-free encoding for bounded N (Theorem 3(c)), exhaustively for small (w, N);
     C3. the prefix-truncation filter of Theorem 4(b) case 3 (subcase 3a, multiplicity counters):
         the worst-case false-positive count in exact arithmetic over a grid of (N, w, delta), and
         a simulation with deletions of colliding keys checking zero false negatives and the
         false-positive bound by enumerating the whole universe.
What it does not check: the lower-bound proofs (these are checked by the Lean kernel via
reproduce.sh, and on paper), subcase 3b of Theorem 4(b), and the dynamic fusion trees cited for
w >= N^(1/K).
"""
import random
import re
import sys
from fractions import Fraction
from math import ceil, comb, floor, log2
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

DECLS = [
    "CellProbeMembership.Internal.probe1_resolution_delta_collapse",
    "CellProbeMembership.Internal.inductive_depth_lower_bound",
    "CellProbeMembership.Internal.contradiction_of_clean_amq_player",
    "CellProbeMembership.Internal.theorem1a_delta_amq_cell_changes",
    "CellProbeMembership.Internal.theorem1a_delta_amq_worst_case_query",
    "CellProbeMembership.Internal.theorem1b_delta_amq_amortized_query",
    "CellProbeMembership.Internal.cor2a_superlinear_space_cell_changes",
    "CellProbeMembership.Internal.cor2a_superlinear_space_worst_case",
    "CellProbeMembership.Internal.cor2b_superlinear_space_sharp_amortized",
    "CellProbeMembership.Internal.cor2c_superlinear_space_uniform",
    "CellProbeMembership.Internal.thm3a_poly_space_superconstant",
    "CellProbeMembership.Internal.thm3a_poly_space_quantitative",
    "CellProbeMembership.Internal.thm3a_poly_space_long_with_deletions",
    "CellProbeMembership.Internal.thm3b_poly_space_sharp_d_probe_cell_changes",
    "CellProbeMembership.Internal.thm3b_poly_space_sharp_d_probe",
    "CellProbeMembership.Internal.thm3b_poly_space_sharp_d_probe_amortized",
    "CellProbeMembership.Internal.thm4a_amq_quantitative",
    "CellProbeMembership.Internal.thm4a_amq_headroom_superconstant",
    "CellProbeMembership.Internal.thm4a_amq_linear_space_quantitative",
    "CellProbeMembership.Internal.thm4a_amq_linear_space_polylog_barrier",
    "CellProbeMembership.Internal.thm5a_ensemble_cell_changes",
    "CellProbeMembership.Internal.thm5b_random_bits_worst_case_lookup",
    "CellProbeMembership.Internal.thm5c_sublog_randomness_lookup_tradeoff",
    "CellProbeMembership.Internal.thm5d_ensemble_amortized_exact",
    "CellProbeMembership.Internal.thm5d_ensemble_amortized_amq",
    "CellProbeMembership.Internal.thm5d_random_bits_amortized_linear_space",
    "CellProbeMembership.Internal.exists_heavy_subset_of_entropy",
    "CellProbeMembership.Internal.thm6a_shannon_entropy_worst_case_lookup",
    "CellProbeMembership.Internal.thm6a_shannon_entropy_amortized_linear_space",
    "CellProbeMembership.Internal.thm6b_per_query_whp_shannon_entropy",
    "CellProbeMembership.Internal.thm6b_per_query_whp_uniform_bits",
    "CellProbeMembership.Internal.thm6b_per_query_sublog_tradeoff",
    "CellProbeMembership.Internal.thm6c_expected_amortized_shannon_entropy",
    "CellProbeMembership.Internal.thm6c_expected_amortized_uniform_bits",
    "CellProbeMembership.Internal.thm6d_on_the_fly_worst_case_lookup",
    "CellProbeMembership.Internal.thm6d_on_the_fly_amortized_linear_space",
    "CellProbeMembership.Decoupled.dec_dyadic_first_probe_hitting",
    "CellProbeMembership.Decoupled.dec_probe1_resolution_delta_collapse",
    "CellProbeMembership.Decoupled.dec_inductive_depth_lower_bound",
    "CellProbeMembership.Decoupled.dec_ensemble_io_cell_changes",
    "CellProbeMembership.Decoupled.dec_worst_case_io_lower_bound",
    "CellProbeMembership.Decoupled.dec_amortized_io_lower_bound",
    "CellProbeMembership.Decoupled.dec_symmetric_amortized_io_lower_bound",
    "CellProbeMembership.Decoupled.thm7a_decoupled_amortized_lower_bound",
    "CellProbeMembership.Decoupled.thm7b_external_memory_io_linear_blocks",
    "CellProbeMembership.Decoupled.thm7b_external_memory_io_poly_blocks",
    "CellProbeMembership.Decoupled.thm7c_subexponential_space_impossibility",
    "CellProbeMembership.Decoupled.thm7c_unbounded_keys_impossibility",
    "CellProbeMembership.Decoupled.thm7d_decoupled_io_shannon_entropy",
    "CellProbeMembership.Decoupled.thm7d_decoupled_io_uniform_bits",
    "CellProbeMembership.Decoupled.thm7d_decoupled_io_deterministic_sharp",
    "CellProbeMembership.Decoupled.thm8a_unlimited_randomness_seq_failure",
    "CellProbeMembership.Decoupled.thm8a_unlimited_randomness_per_op_failure",
    "CellProbeMembership.Decoupled.thm8a_unlimited_randomness_amortized_failure",
    "CellProbeMembership.Decoupled.thm8b_kuszmaul_scaling_per_op",
    "CellProbeMembership.Decoupled.thm8b_kuszmaul_scaling_amortized",
    "CellProbeMembership.Decoupled.thm8c_two_probe_collapse",
    "CellProbeMembership.Decoupled.thm8c_amortized_one_collapse",
    "CellProbeMembership.Decoupled.thm8d_polylog_long_keys_collapse",
    "CellProbeMembership.Decoupled.thm8d_polylog_long_keys_amortized",
    "CellProbeMembership.Decoupled.thm8d_subpoly_long_keys_collapse",
    "CellProbeMembership.Decoupled.thm8d_full_length_refutes_superexp",
    "CellProbeMembership.Parallel.par_dyadic_first_probe_hitting",
    "CellProbeMembership.Parallel.par_direct_round_delta_collapse",
    "CellProbeMembership.Parallel.parDepthExp_two_eq",
    "CellProbeMembership.Parallel.parDepthExp_one_eq",
    "CellProbeMembership.Parallel.K_par_cons_le",
    "CellProbeMembership.Parallel.K_par_singleton_le",
    "CellProbeMembership.Parallel.parDepthExp_singleton_le",
    "CellProbeMembership.Parallel.parDepthExp_one_adaptive_le",
    "CellProbeMembership.Parallel.parDepthExp_pair_le",
    "CellProbeMembership.Parallel.K_par_replicate_le",
    "CellProbeMembership.Parallel.parDepthExp_replicate_le",
    "CellProbeMembership.Parallel.par_inductive_depth_lower_bound",
    "CellProbeMembership.Parallel.par_ensemble_io_cell_changes",
    "CellProbeMembership.Parallel.par_worst_case_io_lower_bound",
    "CellProbeMembership.Parallel.par_symmetric_amortized_lower_bound",
    "CellProbeMembership.Parallel.par_symmetric_amortized_lower_bound_rounds",
    "CellProbeMembership.Parallel.par_symmetric_amortized_lower_bound_oneAdaptive",
    "CellProbeMembership.Parallel.par_cleankill_ensemble_amortized_lower_bound",
    "CellProbeMembership.Parallel.thm9a_k_round_parallel_amortized_lower_bound",
    "CellProbeMembership.Parallel.thm9a_one_round_parallel_amortized_lower_bound",
    "CellProbeMembership.Parallel.thm9b_one_round_adaptive_amortized_lower_bound",
    "CellProbeMembership.Parallel.thm9c_worst_case_shannon_entropy",
    "CellProbeMembership.Parallel.thm9c_worst_case_deterministic_sharp",
    "CellProbeMembership.Parallel.thm9c_randomized_amortized_cleankill_tradeoff",
    "CellProbeMembership.Parallel.thm9d_unlimited_randomness_par_per_op_failure",
    "CellProbeMembership.Parallel.thm9d_two_probe_parallel_collapse",
    "CellProbeMembership.Parallel.thm9d_polylog_long_keys_par_collapse",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "implemented_by", "unsafe", "extern", "opaque"]

# ---------------------------------------------------------------- A. Lean sources


def strip_lean_comments(text):
    """Remove /- ... -/ (nested) and -- line comments, keep string-free Lean code."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def forbidden_hits(text):
    code = strip_lean_comments(text)
    return [t for t in FORBIDDEN if re.search(r"(?<![\w.])" + t + r"(?![\w])", code)]


def parse_axioms(log_text):
    """Map declaration -> set of axioms from `#print axioms` output."""
    flat = " ".join(log_text.split())
    res = {}
    for m in re.finditer(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", flat):
        res[m.group(1)] = {a.strip() for a in m.group(2).split(",") if a.strip()}
    for m in re.finditer(r"'([\w.]+)' does not depend on any axioms", flat):
        res[m.group(1)] = set()
    return res


def check_axioms(log_text, decls):
    ax = parse_axioms(log_text)
    bad = []
    for d in decls:
        if d not in ax:
            bad.append((d, "missing"))
        elif not ax[d] <= ALLOWED_AXIOMS:
            bad.append((d, sorted(ax[d] - ALLOWED_AXIOMS)))
    return bad


def lean_checks(lean_dir, log_path):
    srcs = sorted((lean_dir / "Solution").rglob("*.lean")) + [lean_dir / "VerifyAxioms.lean"]
    assert len(srcs) == 27, len(srcs)
    for f in srcs:
        hits = forbidden_hits(f.read_text(encoding="utf-8"))
        assert not hits, (f.name, hits)
    allsrc = "\n".join(strip_lean_comments(f.read_text(encoding="utf-8")) for f in srcs[:-1])
    va = (lean_dir / "VerifyAxioms.lean").read_text(encoding="utf-8")
    for d in DECLS:
        assert re.search(r"\btheorem " + d.rsplit(".", 1)[1] + r"\b", allsrc), d
        assert ("#print axioms " + d + "\n") in va, d
    bad = check_axioms(log_path.read_text(encoding="utf-8"), DECLS)
    assert not bad, bad
    nlines = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in srcs[:-1])
    return len(srcs) - 1, nlines


# ---------------------------------------------------------------- A2. explicit exponents
# Python transcription of recParams / eMax / depthExp (Solution/Defs.lean) and
# parRecParams / parEMax / parDepthExp (Solution/Parallel/Params.lean).
from functools import lru_cache


@lru_cache(maxsize=None)
def rec_params(L, a, b):
    if L == 0:
        return (a + b + 2, 1)
    d_out, e_out = rec_params(L - 1, a + 1, b + 1)
    r = d_out + a + 3
    b_in = r + max(d_out + 3, e_out + b + 3)
    a_in = a + 3 * r + 4
    d_in, e_in = rec_params(L - 1, a_in, b_in + 1)
    return (max(d_out + r + 2, d_in + 3 * r + a + 5), max(e_out, b_in) + r + e_in + 2)


@lru_cache(maxsize=None)
def e_max(L, a, b, c, lam):
    if L == 0:
        return a + b + c + lam + 10
    d_out, e_out = rec_params(L - 1, a + 1, b + 1)
    r = d_out + a + 3
    b_in = r + max(d_out + 3, e_out + b + 3)
    a_in = a + 3 * r + 4
    d_in = rec_params(L - 1, a_in, b_in + 1)[0]
    d_l = rec_params(L, a, b)[0]
    c_in = a + 3 * r + d_in + c + 4
    lam_out = lam + r + 1
    e_l = d_l + b_in + 5 * r + 2 * a + d_in + c + lam + 20
    return max(e_l, e_max(L - 1, a_in, b_in + 1, c_in, lam), e_max(L - 1, a + 1, b + 1, c, lam_out))


def depth_exp(d):
    return e_max(d, 0, 1, 0, 0)


@lru_cache(maxsize=None)
def par_rec(ws, a, b):
    if not ws:
        return (a + b + 2, 1)
    w, rest = ws[0], ws[1:]
    if w == 0:
        return par_rec(rest, a, b)
    W = w
    d_out, e_out = par_rec(rest, a + 1, b + 1)
    r = W * (d_out + 3) + a
    b_in = r + max(d_out + 3, e_out + b + 3)
    a_in = a + 3 * r + 6
    d_in, e_in = par_rec((w - 1,) + rest, a_in, b_in + 1)
    return (max(d_out + r + 2, d_in + 3 * r + a + 7), max(e_out, b_in) + r + e_in + 2)


@lru_cache(maxsize=None)
def par_e_max(ws, a, b, c, lam):
    if not ws:
        return a + b + c + lam + 10
    w, rest = ws[0], ws[1:]
    if w == 0:
        return par_e_max(rest, a, b, c, lam)
    w1 = w - 1
    d_out, e_out = par_rec(rest, a + 1, b + 1)
    r = (w1 + 1) * (d_out + 3) + a
    b_in = r + max(d_out + 3, e_out + b + 3)
    a_in = a + 3 * r + 6
    d_in = par_rec((w1,) + rest, a_in, b_in + 1)[0]
    c_in = a + 3 * r + d_in + c + 6
    lam_out = lam + r + 1
    step = par_rec(ws, a, b)[0] + b_in + 5 * r + 2 * a + d_in + c + lam + 24
    return max(step, par_e_max((w1,) + rest, a_in, b_in + 1, c_in, lam), par_e_max(rest, a + 1, b + 1, c, lam_out))


def par_depth_exp(ws):
    return par_e_max(tuple(ws), 0, 1, 0, 0)


def lean_evals(log_text):
    """The four `#eval` results printed at the end of logs/axioms.log, in order."""
    tail = log_text.split("depends on axioms")[-1]
    return [int(x) for x in re.findall(r"^(\d+)$", tail, re.M)]


def exponent_checks(log_text):
    vals = (depth_exp(1), depth_exp(2), par_depth_exp([1]), par_depth_exp([2]))
    assert vals == (199, 25059, 209, 4201), vals
    assert lean_evals(log_text) == list(vals), lean_evals(log_text)
    assert Fraction(2, 8 * vals[0]) <= Fraction(1, 796)
    for d in range(1, 5):
        assert par_depth_exp([d]) <= (256 * (d + 1)) ** (d + 2), d
        assert par_depth_exp([1, d]) <= (256 * (d + 1)) ** (2 * d + 4), d
        for k in range(1, 3):
            assert par_depth_exp([d] * k) <= (256 * (d + 1)) ** (2 * (d + 1) ** k), (d, k)
    return vals


# ---------------------------------------------------------------- B. parameter inequalities


def A(L):
    a = 4
    for _ in range(L):
        a = 40 * a * a
    return a


def inequality_failures(Arange=range(4, 61), srange=range(1, 61), wrange=range(4, 129)):
    """Return the list of violated inequalities (empty list = all hold on the ranges)."""
    fails = []
    for L in range(0, 6):  # A_L = 160^(2^L) / 40
        if Fraction(A(L)) != Fraction(160 ** (2 ** L), 40):
            fails.append(("A_closed", L))
    c0 = 2 ** 15
    beta0 = c0 ** 3
    if not (beta0 > 32 and beta0 > 3 * c0 and beta0 > c0):
        fails.append(("beta0", 0))
    for w in wrange:  # Lemma 5 Step 2, item 1 and the final exponent step with D = 1
        if not (2 ** w + w * (2 ** w + 1) + 3 <= 3 * 2 ** (2 * w)):
            fails.append(("K_count", w))
        if not (4 * w + 7 <= 6 * w * 1):
            fails.append(("exp_tail", w))
        if not (2 ** w + 1 <= 2 ** (w + 1)):
            fails.append(("count_plus_one", w))
    for r in range(1, 400):  # Lemma 5 Step 1(1): binom(r+1,2)/(4(r+1)^2) < 1/8
        if not (Fraction(comb(r + 1, 2), 4 * (r + 1) ** 2) < Fraction(1, 8)):
            fails.append(("collisions", r))
    if not (Fraction(24, 25) * Fraction(3, 8) > Fraction(1, 3)):
        fails.append(("good_keys", 0))
    if not (max(80, 9) <= c0):
        fails.append(("c0", 0))
    for a in Arange:  # Theorem 6 bookkeeping, A >= 4, s >= 1
        for s in srange:
            if not (8 * a * a * s >= 8 * a * s + s + 2):
                fails.append(("N1_u", a, s))
            if not (4 * a * s - s - 2 >= a * (s + 1) + 1):
                fails.append(("N4_adv", a, s))
            if not (80 * a * a * s >= 2 * a * (s + 1) + 4 * a * s + 1):
                fails.append(("N4_U", a, s))
            if not (80 * a * a * s >= 2 * a * (s + 1)):
                fails.append(("N4_N", a, s))
            if not (58 * a * a * s - 8 * a * s - s - 1 >= 50 * a * a * s):
                fails.append(("N1_exp", a, s))
    return fails


def _pmul(p, q):
    r = {}
    for (i, j), c in p.items():
        for (k, l), d in q.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return r


def _padd(*ps):
    r = {}
    for p in ps:
        for k, c in p.items():
            r[k] = r.get(k, 0) + c
    return {k: c for k, c in r.items() if c}


def _pc(c):
    return {(0, 0): c}


# Polynomial inequalities in A, s used in the proof of Theorem 6 (each as lhs - rhs >= 0).
POLY_INEQ = {
    "N1_u: 8A^2s >= 8As+s+2": lambda A, s: _padd(_pmul(_pc(8), _pmul(_pmul(A, A), s)), _pmul(_pc(-8), _pmul(A, s)), _pmul(_pc(-1), s), _pc(-2)),
    "N4_adv: 4As-s-2 >= A(s+1)+1": lambda A, s: _padd(_pmul(_pc(4), _pmul(A, s)), _pmul(_pc(-1), s), _pc(-2), _pmul(_pc(-1), _pmul(A, _padd(s, _pc(1)))), _pc(-1)),
    "N4_U: 80A^2s >= 2A(s+1)+4As+1": lambda A, s: _padd(_pmul(_pc(80), _pmul(_pmul(A, A), s)), _pmul(_pc(-2), _pmul(A, _padd(s, _pc(1)))), _pmul(_pc(-4), _pmul(A, s)), _pc(-1)),
    "N1_exp: 58A^2s-8As-s-1 >= 50A^2s": lambda A, s: _padd(_pmul(_pc(8), _pmul(_pmul(A, A), s)), _pmul(_pc(-8), _pmul(A, s)), _pmul(_pc(-1), s), _pc(-1)),
}


def symbolic_failures(A_min=4, s_min=1):
    """Substitute A = A_min + a, s = s_min + sigma (a, sigma >= 0) and expand. If every coefficient is
    nonnegative, the inequality holds for all A >= A_min, s >= s_min. Returns the names that fail
    this sufficient test."""
    A = {(0, 0): A_min, (1, 0): 1}
    s = {(0, 0): s_min, (0, 1): 1}
    return [name for name, f in POLY_INEQ.items() if any(c < 0 for c in f(A, s).values())]


# ---------------------------------------------------------------- C. simulations


class Memory:
    """Sparse cell-probe memory of `size` cells of w bits, all zero initially; counts probes."""

    def __init__(self, size, w):
        self.size, self.w, self.cells, self.probes, self.max_addr = size, w, {}, 0, -1

    def read(self, a):
        assert 0 <= a < self.size, ("address out of range", a, self.size)
        self.probes += 1
        self.max_addr = max(self.max_addr, a)
        return self.cells.get(a, 0)

    def write(self, a, v):
        assert 0 <= a < self.size, ("address out of range", a, self.size)
        assert 0 <= v < 2 ** self.w, ("value too wide", v)
        self.probes += 1
        self.max_addr = max(self.max_addr, a)
        if v:
            self.cells[a] = v
        else:
            self.cells.pop(a, None)


class EpochTrie:
    """Theorem 3(c), case c*log2 N < w <= K*log2 N, N >= N0(c, K). Layout as in the paper."""

    def __init__(self, N, w, c, K, rebuild=True, clear_on_rebuild=True):
        self.N, self.w, self.rebuild_on = N, w, rebuild
        self.clear_on_rebuild = clear_on_rebuild  # mutation hook for stress.py
        self.h = ceil(2 * K / (c - 1))
        self.r0 = ceil(w / self.h)
        h, r0 = self.h, self.r0
        assert h >= 2
        assert isinstance(c, int) and 8 * h * 2 ** r0 <= N ** (c - 1), "N below N0(c,K)"
        self.B = 2 ** r0
        self.pool_blocks = 2 * h * N
        self.live = self.B * (1 + self.pool_blocks)
        self.dlog = self.live + N
        self.meta = self.dlog + 6 * h * N
        self.POOL_TOP, self.LIVE_COUNT, self.DIRTY_COUNT, self.OP_COUNT = (self.meta + i for i in range(4))
        self.total = self.meta + 4
        self.limit = floor(N ** c)
        assert self.total <= self.limit, (self.total, self.limit)
        assert 2 ** w > 6 * h * N + 4 and 2 ** w > self.total
        self.mem = Memory(self.limit, w)
        self.max_pool_top = 0
        self.max_dirty = 0

    def chunks(self, x):
        h, r0 = self.h, self.r0
        y = x << (h * r0 - self.w)  # zero-pad the last chunk
        return [(y >> (r0 * (h - 1 - j))) & (self.B - 1) for j in range(h)]

    def block_base(self, ptr):  # ptr = 1 + block_index; block_index 0 is the root
        return self.B * (ptr - 1)

    def _leaf_addr(self, x, allocate=False, log=None):
        m, ch = self.mem, self.chunks(x)
        ptr = 1
        for j in range(self.h - 1):
            a = self.block_base(ptr) + ch[j]
            nxt = m.read(a)
            if nxt == 0:
                if not allocate:
                    return None
                top = m.read(self.POOL_TOP)
                assert top < self.pool_blocks, "pool overflow"
                m.write(self.POOL_TOP, top + 1)
                self.max_pool_top = max(self.max_pool_top, top + 1)
                nxt = 2 + top  # block index 1 + top (root is block 0)
                m.write(a, nxt)
                log.append(a)
            ptr = nxt
        return self.block_base(ptr) + ch[self.h - 1]

    def _log(self, addrs):
        m = self.mem
        if not addrs:
            return
        dc = m.read(self.DIRTY_COUNT)
        for k, a in enumerate(addrs):
            assert dc + k < 6 * self.h * self.N, "dirty_log overflow"
            m.write(self.dlog + dc + k, a)
        m.write(self.DIRTY_COUNT, dc + len(addrs))
        self.max_dirty = max(self.max_dirty, dc + len(addrs))

    def _place(self, x, j):
        log = []
        leaf = self._leaf_addr(x, allocate=True, log=log)
        self.mem.write(leaf, 1 + j)
        log.append(leaf)
        self._log(log)

    def lookup(self, x):
        leaf = self._leaf_addr(x)
        return leaf is not None and self.mem.read(leaf) != 0

    def _tick(self):
        m = self.mem
        oc = m.read(self.OP_COUNT) + 1
        m.write(self.OP_COUNT, oc)
        return oc

    def insert(self, x):
        oc = self._tick()
        leaf = self._leaf_addr(x)
        if leaf is None or self.mem.read(leaf) == 0:
            lc = self.mem.read(self.LIVE_COUNT)
            assert lc < self.N
            self.mem.write(self.live + lc, x)
            self.mem.write(self.LIVE_COUNT, lc + 1)
            self._place(x, lc)
        if self.rebuild_on and oc == self.N:
            self.rebuild()

    def delete(self, x):
        m = self.mem
        oc = self._tick()
        leaf = self._leaf_addr(x)
        if leaf is not None:
            v = m.read(leaf)
            if v:
                j = v - 1
                last = m.read(self.LIVE_COUNT) - 1
                if j != last:
                    y = m.read(self.live + last)
                    m.write(self.live + j, y)
                    m.write(self._leaf_addr(y), 1 + j)
                m.write(leaf, 0)
                m.write(self.LIVE_COUNT, last)
        if self.rebuild_on and oc == self.N:
            self.rebuild()

    def rebuild(self):
        m = self.mem
        dc = m.read(self.DIRTY_COUNT)
        for k in range(dc):
            a = m.read(self.dlog + k)
            if self.clear_on_rebuild:
                m.write(a, 0)
        for a in (self.POOL_TOP, self.DIRTY_COUNT, self.OP_COUNT):
            m.write(a, 0)
        lc = m.read(self.LIVE_COUNT)
        for j in range(lc):
            self._place(m.read(self.live + j), j)
        self.check_trie_logged()

    def check_trie_logged(self):
        """Invariant (inspected without probes): every nonzero cell of the root block and the pool
        is listed in dirty_log[0 .. dirty_count), so the next rebuild restores them to zero."""
        cells = self.mem.cells
        dc = cells.get(self.DIRTY_COUNT, 0)
        logged = {cells.get(self.dlog + k, 0) for k in range(dc)}
        stray = [a for a in cells if a < self.live and a not in logged]
        assert not stray, ("trie cell not in dirty_log", stray[:3])


def run_trie(N, w, c, K, m, seed, rebuild=True, clear_on_rebuild=True):
    """Random valid sequence of m operations; returns (structure, total probes) or raises."""
    rng = random.Random(seed)
    T = EpochTrie(N, w, c, K, rebuild=rebuild, clear_on_rebuild=clear_on_rebuild)
    X = set()
    pool = [rng.randrange(2 ** w) for _ in range(3 * N)]
    # include keys sharing long prefixes, to force deep shared paths
    base = rng.randrange(2 ** w)
    pool += [base ^ (1 << i) for i in range(min(w, N))]
    for _ in range(m):
        r = rng.random()
        x = rng.choice(pool)
        if r < 0.4 and len(X) < N:
            T.insert(x)
            X.add(x)
        elif r < 0.7 and X:
            y = rng.choice(sorted(X))
            T.delete(y)
            X.discard(y)
        else:
            assert T.lookup(x) == (x in X), ("wrong answer", x)
    for x in list(X)[:50] + pool[:50]:
        assert T.lookup(x) == (x in X)
    return T, T.mem.probes


def trie_checks():
    cases = [(256, 32, 3, 4), (256, 30, 3, 4), (64, 40, 4, 8), (128, 25, 3, 4)]
    total_ops = 0
    for (N, w, c, K) in cases:
        assert c * log2(N) < w <= K * log2(N), (N, w, c, K)
        for seed in range(3):
            m = 5 * N + 17
            T, probes = run_trie(N, w, c, K, m, seed)
            h = T.h
            assert probes <= (14 * h + 14) * m, (probes, (14 * h + 14) * m)
            assert T.max_pool_top <= 2 * (h - 1) * N < 2 * h * N
            assert T.max_dirty <= 2 * h * N
            assert T.mem.max_addr < T.limit
            total_ops += m
        # no rebuilds, at most 2N operations: O(h) probes per operation in the worst case
        T = EpochTrie(N, w, c, K, rebuild=False)
        rng, X = random.Random(99), set()
        for _ in range(2 * N):
            x = rng.randrange(2 ** w)
            before = T.mem.probes
            if len(X) < N and rng.random() < 0.6:
                T.insert(x)
                X.add(x)
            elif X and rng.random() < 0.5:
                y = rng.choice(sorted(X))
                T.delete(y)
                X.discard(y)
            else:
                assert T.lookup(x) == (x in X)
            assert T.mem.probes - before <= 6 * T.h + 10
        total_ops += 2 * N
    return len(cases), total_ops


def encode_small(X, N, w):
    """Count-free encoding of a set X of <= N keys of w bits in N cells (bounded-N case)."""
    if w == 1:
        assert N == 2
        return [1 if 0 in X else 0, 1 if 1 in X else 0]
    if not X:
        return [0] * N
    if X == {0}:
        return [1] + [0] * (N - 1)
    s = sorted(X)
    return s + [s[-1]] * (N - len(s))


def decode_small(cells, N, w):
    if w == 1:
        return {k for k in (0, 1) if cells[k]}
    if all(v == 0 for v in cells):
        return set()
    if N >= 2 and cells[0] > cells[1]:
        return {0}
    return set(cells)


def small_encoding_checks():
    from itertools import combinations
    n = 0
    for w in range(1, 5):
        for N in range(2, min(2 ** w, 6) + 1):
            if w == 1 and N != 2:
                continue
            seen = {}
            for k in range(0, N + 1):
                for X in combinations(range(2 ** w), k):
                    X = set(X)
                    cells = encode_small(X, N, w)
                    assert len(cells) == N and all(0 <= v < 2 ** w for v in cells)
                    assert decode_small(cells, N, w) == X, (w, N, X, cells)
                    key = tuple(cells)
                    assert key not in seen or seen[key] == X
                    seen[key] = X
                    n += 1
    return n


def filter_prefix_bits(N, delta):
    """w' = ceil(log2 N + log2(1/delta)) computed exactly for rational delta."""
    t = Fraction(N) / Fraction(delta)
    k = 0
    while Fraction(2 ** k) < t:
        k += 1
    return k  # smallest k with 2^k >= N/delta, i.e. ceil(log2(N/delta))


def worst_false_positives(N, w, wp):
    """Max over sets X with |X| <= N of #{x not in X sharing an occupied w'-bit prefix}."""
    per = 2 ** (w - wp)
    best = 0
    for k in range(0, N + 1):  # k keys in k distinct prefixes covers the most
        if k <= 2 ** wp:
            best = max(best, k * per - k)
    return best


def fp_grid_checks(prefix_bits=filter_prefix_bits):
    n = 0
    for w in range(4, 41):
        for N in (2, 3, 5, 16, 100, 1000):
            if N > 2 ** w:
                continue
            for delta in [Fraction(1, 2 ** k) for k in range(2, 30)] + [Fraction(3, 1000), Fraction(1, 7), Fraction(2, 9)]:
                if not (delta > Fraction(N, 2 ** w)):  # case 3 needs log2(1/delta) < w - log2 N
                    continue
                wp = prefix_bits(N, delta)
                assert wp <= w
                assert Fraction(2 ** (w - wp)) <= delta * 2 ** w / N
                assert worst_false_positives(N, w, wp) <= delta * 2 ** w, (N, w, delta, wp)
                n += 1
    return n


class CounterFilter:
    """Theorem 4(b) subcase 3a: prefix h(x) of w' bits; trie (root 2^ceil(log2 N), then levels of
    branching 2^floor(log2 C)) whose depth-h' cells hold exact multiplicities m(y)."""

    def __init__(self, N, w, C, delta, decrement=True):
        self.N, self.w, self.decrement = N, w, decrement
        self.wp = filter_prefix_bits(N, delta)
        self.t = ceil(log2(N))
        self.b = floor(log2(C))
        self.ell = self.wp - self.t
        assert self.ell >= 1 and self.b >= 1
        self.hp = ceil(self.ell / self.b)
        self.root = 2 ** self.t
        self.blk = 2 ** self.b
        self.pool_blocks = 2 * self.hp * N
        self.TOP = self.root + self.blk * self.pool_blocks
        self.size = self.TOP + 1
        assert self.size <= (2 + 2 * self.hp * C) * N + 1
        self.mem = Memory(self.size, w)

    def path(self, x):
        y = x >> (self.w - self.wp)  # top w' bits
        bucket = y >> self.ell
        rem = (y & ((1 << self.ell) - 1)) << (self.hp * self.b - self.ell)
        chunks = [(rem >> (self.b * (self.hp - 1 - j))) & (self.blk - 1) for j in range(self.hp)]
        return bucket, chunks

    def _cell(self, x, allocate):
        m = self.mem
        bucket, ch = self.path(x)
        a = bucket
        for j in range(self.hp):
            p = m.read(a)
            if p == 0:
                if not allocate:
                    return None
                top = m.read(self.TOP)
                assert top < self.pool_blocks, "pool overflow"
                m.write(self.TOP, top + 1)
                p = top + 1
                m.write(a, p)
            a = self.root + self.blk * (p - 1) + ch[j]
        return a

    def _bounded(self, f, *args):
        before = self.mem.probes
        r = f(*args)
        assert self.mem.probes - before <= 4 * self.hp + 2, "probe bound per operation"
        return r

    def lookup(self, x):
        return self._bounded(self._lookup, x)

    def insert(self, x):
        return self._bounded(self._insert, x)

    def delete(self, x):
        return self._bounded(self._delete, x)

    def _lookup(self, x):
        a = self._cell(x, False)
        return a is not None and self.mem.read(a) > 0

    def _insert(self, x):
        a = self._cell(x, True)
        self.mem.write(a, self.mem.read(a) + 1)

    def _delete(self, x):
        a = self._cell(x, False)
        assert a is not None
        v = self.mem.read(a)
        self.mem.write(a, v - 1 if self.decrement else 0)


def filter_run(N, w, C, delta, m, seed, decrement=True, every=None):
    rng = random.Random(seed)
    F = CounterFilter(N, w, C, delta, decrement=decrement)
    X = set()
    shift = w - F.wp
    keys = [rng.randrange(2 ** w) for _ in range(N)]
    keys += [(k >> shift << shift) | rng.randrange(2 ** shift) for k in keys[: N // 2]]  # collisions
    checks = 0
    for step in range(m):
        if len(X) < N and (not X or rng.random() < 0.55):
            x = rng.choice([k for k in keys if k not in X] or [rng.randrange(2 ** w)])
            if x in X:
                continue
            F.insert(x)
            X.add(x)
        else:
            y = rng.choice(sorted(X))
            F.delete(y)
            X.discard(y)
        for x in X:
            assert F.lookup(x), ("false negative", x)
        if every and step % every == 0:
            fp = sum(1 for z in range(2 ** w) if z not in X and F.lookup(z))
            assert fp <= delta * 2 ** w, (fp, delta * 2 ** w)
            checks += 1
    return F, checks


def filter_checks():
    full = 0
    for (N, w, C, delta) in [(16, 16, 32, Fraction(1, 16)), (8, 14, 64, Fraction(1, 32)), (12, 15, 20, Fraction(3, 100))]:
        assert C > w and delta > Fraction(N, 2 ** w)
        F, checks = filter_run(N, w, C, delta, 2 * N, seed=N, every=3)
        full += checks
    return full


def paper_number_checks(paper):
    """Every occurrence in the paper text of the exponents quoted from Section 5 agrees with the
    computed values; each expected form must occur at least once."""
    e1, e2, p1, p2 = depth_exp(1), depth_exp(2), par_depth_exp([1]), par_depth_exp([2])
    expected = {
        "E(1) = ": e1, "E(2) = ": e2,
        "E_{\\mathrm{par}}((1)) = ": p1, "E_{\\mathrm{par}}((2)) = ": p2,
        "(\\log_2 N)^{E(2)+2}} = 2^{-(\\log_2 N)^{": e2 + 2,
        "(\\log_2 N)^{E_{\\mathrm{par}}((2))+2}} = 2^{-(\\log_2 N)^{": p2 + 2,
        "e_1$ is at most $1/": 8 * e1 // 2,
    }
    for prefix, val in expected.items():
        hits = [m.end() for m in re.finditer(re.escape(prefix), paper)]
        assert hits, ("missing in paper", prefix)
        for h in hits:
            got = re.match(r"\d+", paper[h:])
            assert got and int(got.group()) == val, (prefix, got and got.group(), val)
    # Table 2 and abstract: the two failure-probability exponents
    for val in (e2 + 2, p2 + 2):
        assert paper.count("(\\log_2 N)^{%d}" % val) >= 2, val
    for bad in re.findall(r"\(\\log_2 N\)\^\{(\d+)\}", paper):
        assert int(bad) in (e2 + 2, p2 + 2), ("unexpected exponent in text", bad)
    assert 8 * e1 == 1592 and Fraction(2, 8 * e1) == Fraction(1, 796)
    return len(expected)


def paper_appendix_check():
    """Appendix A of paper/main.md must contain each Lean statement verbatim."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("lean_statements", HERE / "lean_statements.py")
    LS = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(LS)
    paper = (ROOT / "paper" / "main.md").read_text(encoding="utf-8")
    for d, fname, stmt in LS.statements(ROOT / "lean", DECLS):
        assert stmt in paper, ("statement missing from paper appendix", d)
    return len(DECLS)


def main():
    nfiles, nlines = lean_checks(ROOT / "lean", ROOT / "logs" / "axioms.log")
    napp = paper_appendix_check()
    nnum = paper_number_checks((ROOT / "paper" / "main.md").read_text(encoding="utf-8"))
    print(f"[ok] paper text: the {nnum} quoted exponent values of Section 5 agree with the computed E and E_par")
    print(f"[ok] paper/main.md Appendix A reproduces all {napp} Lean statements verbatim")
    print(f"[ok] Lean sources: {nfiles} files, {nlines} lines, no forbidden tokens; "
          f"{len(DECLS)} declarations stated and listed in VerifyAxioms.lean")
    print(f"[ok] logs/axioms.log: all {len(DECLS)} declarations use only propext, Classical.choice, Quot.sound")
    ev = exponent_checks((ROOT / "logs" / "axioms.log").read_text(encoding="utf-8"))
    print(f"[ok] exponents E(1), E(2), E_par((1)), E_par((2)) = {ev} by the Python transcription and by Lean #eval; "
          "E_par bounds for d <= 4 hold")
    fails = inequality_failures()
    assert fails == [], fails[:5]
    assert symbolic_failures() == [], symbolic_failures()
    print(f"[ok] {len(POLY_INEQ)} polynomial inequalities of Theorem 6 hold for all A >= 4, s >= 1 (nonnegative coefficients); "
          "other parameter inequalities of Lemma 5 and Theorem 6 hold on the checked ranges")
    ncases, nops = trie_checks()
    print(f"[ok] Theorem 3(c) epoch trie: {ncases} parameter sets, {nops} random operations, "
          "correct after every operation, space <= floor(N^c), no overflow")
    nenc = small_encoding_checks()
    print(f"[ok] bounded-N count-free encoding: {nenc} sets encoded and decoded uniquely")
    ngrid = fp_grid_checks()
    print(f"[ok] Theorem 4(b) case 3 worst-case false positives <= delta*2^w on {ngrid} grid points")
    nfull = filter_checks()
    print(f"[ok] Theorem 4(b) subcase 3a counter filter: zero false negatives, <= 4h'+2 probes per operation; {nfull} full-universe false-positive counts within bound")
    print(f"[VERIFIED] ALL ASSERTIONS ({len(DECLS)} Lean declarations, {ncases} trie parameter sets, "
          f"{nenc} small encodings, {ngrid} filter grid points, {nfull} full-universe filter counts)")


if __name__ == "__main__":
    main()
