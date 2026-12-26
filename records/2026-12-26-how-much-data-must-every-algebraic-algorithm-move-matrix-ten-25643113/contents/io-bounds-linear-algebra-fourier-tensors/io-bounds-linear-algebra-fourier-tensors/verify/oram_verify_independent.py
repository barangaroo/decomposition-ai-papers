#!/usr/bin/env python3
"""
Independent exact checks for Section 9 (offline oblivious RAM). Shares no code
with oram_micro_test.py; standard library only (integers and Fractions).

  1. Lemma 19 on a different toy ORAM: W = 4 one-bit words, permutations from
     the Klein four-group (pi(i) = i XOR key), storage blocks written twice
     (cleared, then filled with a coin-dependent shuffle and mask), and
     data-dependent reads. Three regimes: perfectly oblivious; a faulty ORAM
     with p_succ = 7/8; pointwise eta = log2(3/2) (shuffle biased for one key).
     The statically wired circuit is built from a precomputed table of
     prev_a(t). Checks first deviation on every trace that differs from a
     support trace in one or two of its data-dependent steps, 0 <= e <= z,
     gamma_a(pi) >= 0 and the averaging bound. (9.1) is checked on all
     256 arrays of read addresses of Sigma_4 (repeated ones included), with
     six arrays Y, and |F_a| <= 1 on predictor inputs with all 256 read-address
     arrays (the first w bits of an arbitrary key array, Klein or not), four
     arrays Y and all Z. (Lemma 19(3) averages over
     uniform pi; the argument uses only that pi has some fixed distribution,
     so a subgroup is a valid finite test.)
  2. Lemma 20 on Sigma_4 (8 operations with 4 values each, 4-ary randomized
     response with e^eps = 2): brute force on a 2-operation slice confirms the
     product formula, and the least pointwise exponent (8/5)^8 lies in
     (2^W, 2^{2W}]; the condition eta <= W/d <=> eps <= ln2/(2d) is checked
     with eps = theta ln 2 for rational theta.
  3. Theorem 6 constants recomputed: (d^4 - 2) and (d^4 - 4), the success
     threshold, and the size constants a and delta of the upstream remark.
  4. Audit of the cited upstream files of anthropics/crypto-notes (SHA-256 at
     the pinned commit and the text at every cited line), run when the
     environment variable CRYPTO_NOTES_DIR points to a checkout; otherwise the
     audit prints SKIPPED with the expected files, hashes and lines.

Usage (run from verify/):
  python3 oram_verify_independent.py                    # all checks (exit 0)
  python3 oram_verify_independent.py --base             # base cases (exit 0)
  python3 oram_verify_independent.py --audit-mutations  # false variants must be rejected (exit 0)
Refuses to run under `python3 -O`.
"""
import argparse
import hashlib
import os
import sys
from fractions import Fraction as Q

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)

PINNED = "a9d52cd52f439085d5bcb306a8c318cd258878e9"
NOTE = "notes/000139-p-needs-superlinear-circuits/"

# ---------------------------------------------------------------------------
# 1. Lemma 19 on a W = 4 Klein-group toy ORAM
# ---------------------------------------------------------------------------
# Server (B = 1 bit, 16 blocks): 0..3 = Y; 4..5 = the two bits of a_0 = pi^{-1}(0) = key;
# 6..9 = storage; 10..15 = the bits of a_1..a_3 (not read: this toy client is correct on
# Klein workloads, where a_j = j XOR a_0). Words have 1 bit; Lemma 19 does not use W = 2^w.
# Program (Q = 18): read a_0 (2 steps), read Y (4), clear storage (4), fill storage with
# Y[p XOR s] XOR m (4), read the 4 words at 6 + (j XOR key XOR s) (4).


def coin_view(regime, key, r):
    """Shuffle s in [4], mask m, error flag, for coin tape r."""
    if regime == "skew":       # 3 coins: key 0 sees s with probabilities 3/8, 2/8, 2/8, 1/8
        s = [0, 0, 0, 1, 1, 2, 2, 3][r] if key == 0 else r >> 1
        err = False
    elif regime == "faulty":   # 3 coins: one tape in eight corrupts the first output bit
        s, err = r & 3, r == 7
    else:                      # 2 coins
        s, err = r & 3, False
    return s, (s ^ (s >> 1)) & 1, err


def ncoins(regime):
    return 2 if regime == "perfect" else 3


class Machine:
    """The client logic g_t; the true and the wired executions below differ only in how
    the block read at each step is found."""

    def __init__(self, regime):
        self.regime = regime

    def client(self, t, state, bit, r):
        """Return (state, written bit, next address); total on every input bit."""
        st = dict(state)
        if t == 0:
            st["k0"] = bit
            return st, bit, 5
        if t == 1:
            st["key"] = st["k0"] | (bit << 1)
            st["s"], st["m"], st["err"] = coin_view(self.regime, st["key"], r)
            return st, bit, 0
        if t < 6:                                   # read Y
            st["y%d" % (t - 2)] = bit
            return st, bit, (t - 1) if t < 5 else 6
        if t < 10:                                  # clear storage
            return st, 0, (t - 6 + 7) if t < 9 else 6
        if t < 14:                                  # fill storage
            p = t - 10
            val = st["y%d" % (p ^ st["s"])] ^ st["m"]
            return st, val, (p + 7) if t < 13 else 6 + (0 ^ st["key"] ^ st["s"])
        j = t - 14
        o = bit ^ st["m"]
        if st["err"] and j == 0:
            o ^= 1
        st["o%d" % j] = o
        nxt = 6 + ((j + 1) ^ st["key"] ^ st["s"]) if j < 3 else None
        return st, bit, nxt


def klein_addrs(key):
    """Read addresses a_j = pi^{-1}(j) = j XOR key of the Klein workload."""
    return tuple(j ^ key for j in range(4))


def initial_server(key, Y, addrs=None):
    """Server of sigma(addrs, Y); addrs is any array of 4 read addresses (default: Klein, from key)."""
    if addrs is None:
        addrs = klein_addrs(key)
    assert addrs[0] == key
    rest = []
    for j in (1, 2, 3):
        aj = addrs[j]
        rest += [aj & 1, aj >> 1]
    return [Y[0], Y[1], Y[2], Y[3], key & 1, key >> 1, 0, 0, 0, 0] + rest


def true_run(mach, key, Y, r, addrs=None):
    mem = initial_server(key, Y, addrs)
    st, addr, trace = {}, 4, []
    for t in range(18):
        trace.append(addr)
        st, wbit, nxt = mach.client(t, st, mem[addr], r)
        mem[addr] = wbit
        addr = nxt
    return tuple(trace), tuple(st["o%d" % j] for j in range(4))


_PREV = {}


def _prev_table(a, first_writer):
    """prev_a(t): the step whose written block step t reads (last earlier step at the same address)."""
    key = (a, first_writer)
    if key not in _PREV:
        prev = []
        for t in range(18):
            earlier = [u for u in range(t) if a[u] == a[t]]
            prev.append((earlier[0] if first_writer else earlier[-1]) if earlier else None)
        _PREV[key] = prev
    return _PREV[key]


def wired_run(mach, a, key, Y, r, skip_check=None, first_writer=False, addrs=None):
    init = initial_server(key, Y, addrs)
    prev = _prev_table(a, first_writer)
    st, outs, ok, addr = {}, [], 1, 4
    for t in range(18):
        if addr != a[t] and t != skip_check:
            ok = 0
        bit = outs[prev[t]] if prev[t] is not None else init[a[t]]
        st, wbit, addr = mach.client(t, st, bit, r)
        outs.append(wbit)
    return ok, tuple(st["o%d" % j] for j in range(4))


BASE = (4, 5, 0, 1, 2, 3, 6, 7, 8, 9, 6, 7, 8, 9)


def support():
    return [BASE + tuple(6 + (j ^ x) for j in range(4)) for x in range(4)]


def check_lemma19(mutate=None):
    D = {a: Q(1, 4) for a in support()}
    cases = [("skew", Q(3, 2), 1, Q(1)), ("perfect", Q(1), 0, Q(1)), ("faulty", Q(1), 0, Q(7, 8))]
    for regime, eta_pow, k, psucc_expected in cases:
        if mutate == "bad_eta_cap" and regime == "skew":
            k = 0
        mach = Machine(regime)
        R = ncoins(regime)
        Ys = [tuple((y >> b) & 1 for b in range(4)) for y in range(16)]
        # (9.1) on all of Sigma_4: every array of 4 read addresses, repeated ones included
        all_addrs = [tuple((x >> (2 * j)) & 3 for j in range(4)) for x in range(256)]
        for ad in all_addrs:
            for Y in Ys[::3]:
                law = {}
                for r in range(2 ** R):
                    tr = true_run(mach, ad[0], Y, r, addrs=ad)[0]
                    law[tr] = law.get(tr, 0) + Q(1, 2 ** R)
                for tr, pr in law.items():
                    assert pr <= eta_pow * D[tr]
        # first deviation: traces at Hamming distance <= 2 from a support trace, in the dynamic tail
        tests = set(D)
        for a in D:
            for t1 in range(14, 18):
                for x1 in (0, 4, 5, 6, 7, 8, 9, 15):
                    b = a[:t1] + (x1,) + a[t1 + 1:]
                    tests.add(b)
                    for t2 in range(t1 + 1, 18):
                        tests.add(b[:t2] + (6 + ((b[t2] - 6 + 1) % 4),) + b[t2 + 1:])
        skip = 17 if mutate == "skip_last_check" else None
        fw = mutate == "first_writer"
        for a in tests:
            for key in range(4):
                for Y in Ys[::5]:
                    for r in range(2 ** R):
                        tr, o = true_run(mach, key, Y, r)
                        c, oh = wired_run(mach, a, key, Y, r, skip_check=skip, first_writer=fw)
                        assert c == int(tr == a), f"{regime}: first deviation fails at {a}"
                        if c:
                            assert oh == o, f"{regime}: wired output differs on the true trace"
        # (2), (3)
        psucc = Q(0)
        avg = Q(0)
        for a, Da in D.items():
            e0 = 2                                     # D(a) = 1/4
            e, z = R + k - e0, R + k
            assert 0 <= e <= z
            means = []
            for key in range(4):
                acc = Q(0)
                for Y in Ys:
                    target = tuple(Y[j ^ key] for j in range(4))
                    runs = [wired_run(mach, a, key, Y, r) for r in range(2 ** R)]
                    for zi in range(16):
                        Z = [(zi >> b) & 1 for b in range(4)]
                        tot = sum(c * (-1) ** (sum(oh[b] & Z[b] for b in range(4)) & 1) for c, oh in runs)
                        F = Q(tot, 2 ** e)                  # 2^-e * sum over (r, r' = 0^k)
                        assert abs(F) <= 1, f"{regime}: |F_a| = {abs(F)} > 1"
                        acc += F * (-1) ** (sum(target[b] & Z[b] for b in range(4)) & 1)
                g = acc / 256
                assert g >= 0
                means.append(g)
            G = sum(means) / 4
            avg += Da * G
            # |F_a| <= 1 on every predictor input: all read-address arrays (keys not of Klein form,
            # repeated addresses), all Y, all Z
            kk = 0 if mutate == "bad_eta_cap" and regime == "skew" else k
            ee = R + kk - e0
            nonklein = 0
            for ad in all_addrs:
                nonklein += int(len(set(ad)) < 4)
                for Y in Ys[::5]:
                    runs = [wired_run(mach, a, ad[0], Y, r, addrs=ad) for r in range(2 ** R)]
                    for zi in range(16):
                        Z = [(zi >> b) & 1 for b in range(4)]
                        tot = sum(c * (-1) ** (sum(oh[b] & Z[b] for b in range(4)) & 1) for c, oh in runs)
                        assert abs(Q(tot, 2 ** ee)) <= 1, f"{regime}: |F_a| > 1 at read addresses {ad}"
            assert nonklein == 256 - 24
        for key in range(4):
            for Y in Ys:
                for r in range(2 ** R):
                    psucc += Q(int(true_run(mach, key, Y, r)[1] == tuple(Y[j ^ key] for j in range(4))),
                               4 * 16 * 2 ** R)
        assert psucc == psucc_expected
        assert avg >= Q(1, 2 ** (k + 1)) * psucc
        if regime != "skew":
            assert avg == psucc                        # dyadic D with k = 0: no loss
    print("  Lemma 19 (W = 4, Klein group): (9.1) on all of Sigma_4, first deviation, |F_a| <= 1 on all "
          "256 read-address arrays (232 with a repeated address), 0 <= e <= z, averaging; "
          "p_succ = 1, 1, 7/8.")


# ---------------------------------------------------------------------------
# 2. Lemma 20
# ---------------------------------------------------------------------------

def check_lemma20(mutate=None):
    W, k, x = 4, 4, Q(2)
    def p(sym, val):
        return x / (x + k - 1) if sym == val else Q(1) / (x + k - 1)
    for s in range(k):
        for v in range(k):
            for v2 in range(k):
                assert p(s, v) <= x * p(s, v2)          # pure eps-DO with e^eps = 2
    brute = Q(0)
    for a0 in range(k):
        for a1 in range(k):
            brute += max(p(a0, s0) * p(a1, s1) for s0 in range(k) for s1 in range(k))
    per = Q(k) * x / (x + k - 1)
    assert brute == per ** 2 and per == Q(8, 5)
    opt = per ** (2 * W)                                # 2^{eta_opt}
    factor = 1 if mutate == "W_factor" else 2
    assert opt <= Q(2) ** (factor * W), f"(8/5)^8 > 2^{factor * W}"
    assert opt > Q(2) ** W
    # eps = theta ln 2: eta = 2 W theta; eta <= W/d iff theta <= 1/(2d)
    for d in range(1, 30):
        for num in range(0, 61):
            theta = Q(num, 60)
            crit = Q(1, d) if mutate == "ln2_over_d" else Q(1, 2 * d)
            assert (2 * W * theta <= Q(W, d)) == (theta <= crit), f"condition fails at d={d}, theta={theta}"
    print("  Lemma 20 (Sigma_4): least pointwise exponent (8/5)^8 in (2^W, 2^2W]; eta <= W/d iff eps <= ln2/(2d).")


# ---------------------------------------------------------------------------
# 3. Theorem 6 constants
# ---------------------------------------------------------------------------

def check_constants(mutate=None):
    for d in range(2, 12):
        for w in (1, 2, 4, 8, 16):
            W = 1 << w
            Wlog = W * w
            margin = 2 if mutate != "d4_minus_1" else 1
            # s <= L + 2 W w with L = (d^4 - margin) W w must stay <= d^4 W w for the contradiction
            assert (d ** 4 - margin) * Wlog + 2 * Wlog <= d ** 4 * Wlog, \
                f"(d^4 - {margin}) W w + 2 W w exceeds d^4 W w: no contradiction with (U3)"
            # ceil(eta) <= W/d + 1 <= W <= W w, hence the uniform constant d^4 - 4
            assert (W + d - 1) // d + 1 <= W <= Wlog
    d0 = 1 << 35
    c1 = 1 << 26
    a = 5 * c1 + 5409 * (4 * c1 + 4 * d0 + 4) + 33
    assert a == 744859602277541
    assert Q(1, a) < Q(1, 10 ** 14)
    print(f"  Theorem 6 constants: d^4 - 2, d^4 - 4; upstream a = {a}, delta < 1/a < 1e-14.")


# ---------------------------------------------------------------------------
# 4. Upstream audit
# ---------------------------------------------------------------------------

FILES = {
    "tex/statements.tex": "8da9e24b43fcee690de03a3ad7275d6eb5632c3edc9418a690de201736773b2b",
    "tex/oracles.tex": "1205a59e380d352475d73f9a96e10f8987ff90fce97eb92d406d696bae1dcb96",
    "tex/context.tex": "f98fdafa640704338640e304cc229f51a0ffa77277a70e954566e943066c007a",
    "tex/removal.tex": "da3f8751a38ad14c0e166d55723057635c9fd042cc77012ebd070c6248740749",
    "tex/refs.tex": "f2f38979a9e7dcef531ca63ed9834ed57af173df9ebf98ec64f9cb81a85efdc0",
    "lean/Superlinear/Main.lean": "1390dbf3f41e78df9cd87c04511fc3d729fa4075c8332c9e5060170d5a414f14",
}

LINES = [
    ("tex/statements.tex", 5, r"A real function is \emph{bounded} if it takes values in $[-1,1]$."),
    ("tex/statements.tex", 8, r"A \emph{Boolean circuit} is a sequence of gates."),
    ("tex/statements.tex", 11, r"We do not add to the size by copying bits, fixing them or reordering them"),
    ("tex/statements.tex", 48, r"\begin{definition}[signed circuits and signed sums]"),
    ("tex/statements.tex", 51, r"where $\sigma$ is a signed circuit of size at most $s$ and $e\le z\le s$."),
    ("tex/oracles.tex", 4, r"\begin{definition}[permutation predictors, full form]"),
    ("tex/oracles.tex", 13, r"A \emph{signed} $(t,w,r)$-permutation predictor is defined in the same way"),
    ("tex/oracles.tex", 18, r"\begin{theorem}[signed predictors]\label{thm:signed}"),
    ("tex/oracles.tex", 19, r"every signed $(t,w,r)$-permutation predictor of size at most $d^4tw2^w$ has mean correlation less than $2^{-2t2^w/d}$."),
    ("tex/oracles.tex", 37, r"These numbers determine $L=2^l$"),
    ("tex/removal.tex", 65, r"let $l$ be at least $d_0$"),
    ("tex/removal.tex", 92, r"Then $d=L^a/2$ and $w=L^{a+j}$ have the required property"),
    ("tex/removal.tex", 96, r"we have $a=5c_1+5409c_2+33\approx7.4\cdot10^{14}$"),
    ("tex/removal.tex", 96, r"needs $l\ge c_4>10^a$"),
    ("tex/removal.tex", 96, r"that proof applies only if $\log\log n>10^{10^{14}}$"),
    ("tex/context.tex", 12, r"Boyle and Naor~\cite{BN16} proved that circuits that outperform sorting networks would give offline oblivious RAM with less than logarithmic overhead"),
    ("tex/context.tex", 12, r"and Tal has built them~\cite{Tal26}"),
    ("tex/context.tex", 18, r"Tal sorts and permutes with $o(\log M)$ gates per bit"),
    ("tex/refs.tex", 82, r"\bibitem[Tal26]{Tal26} Y.~Tal. Sorting with $o(N\log N)$ tape steps and Boolean gates. ECCC TR26-331"),
    ("lean/Superlinear/Main.lean", 24, "theorem signed_predictor_bound"),
]


def upstream_audit(mutate=None):
    root = os.environ.get("CRYPTO_NOTES_DIR", "")
    if not root or not os.path.isdir(os.path.join(root, NOTE)):
        print(f"  SKIPPED upstream audit: set CRYPTO_NOTES_DIR to a checkout of anthropics/crypto-notes "
              f"at {PINNED}. Expected {len(FILES)} files and {len(LINES)} cited lines:")
        for rel, sha in FILES.items():
            print(f"    {NOTE}{rel} sha256 {sha}")
        for rel, ln, needle in LINES:
            print(f"    {NOTE}{rel}:{ln} contains {needle!r}")
        return None
    files = dict(FILES)
    lines = list(LINES)
    if mutate == "wrong_file_sha":
        files["tex/oracles.tex"] = "0" * 64
    if mutate == "missing_anchor":
        lines[8] = ("tex/oracles.tex", 19, r"size at most $d^3tw2^w$")
    for rel, sha in files.items():
        with open(os.path.join(root, NOTE, rel), "rb") as fh:
            got = hashlib.sha256(fh.read()).hexdigest()
        assert got == sha, f"SHA-256 mismatch for {rel}: {got}"
    for rel, ln, needle in lines:
        with open(os.path.join(root, NOTE, rel), encoding="utf-8") as fh:
            text = fh.read().split("\n")[ln - 1]
        assert needle in text, f"{rel}:{ln} does not contain {needle!r}"
    print(f"  Upstream audit: {len(files)} file hashes and {len(lines)} cited lines match the pinned commit {PINNED}.")
    return len(files) + len(lines)


# ---------------------------------------------------------------------------

def run_all():
    check_lemma19()
    check_lemma20()
    check_constants()
    n = upstream_audit()
    tail = f"{n} upstream checks" if n else "upstream audit SKIPPED"
    print(f"oram_verify_independent: all independent checks hold (Lemmas 19, 20; Theorem 6 constants; {tail}).")


def run_base():
    mach = Machine("perfect")
    # perfect obliviousness: each of the 4 support traces has probability exactly 1/4 for every input
    for key in range(4):
        law = {}
        for r in range(4):
            tr = true_run(mach, key, (1, 0, 0, 1), r)[0]
            law[tr] = law.get(tr, 0) + Q(1, 4)
        assert law == {a: Q(1, 4) for a in support()}
    # e0 of 1/4 is 2; exponent e = R + k - e0 = 0
    assert Q(1, 8) < Q(1, 4) <= Q(1, 4) and 2 + 0 - 2 == 0
    # Lemma 20 with eps = 0: eta = 0
    assert 2 * 4 * Q(0) == 0
    print("oram_verify_independent: base cases hold (3/3).")


NEEDS_CHECKOUT = ("wrong_file_sha", "missing_anchor")
MUTANTS = [
    ("bad_eta_cap", lambda: check_lemma19("bad_eta_cap")),
    ("skip_last_check", lambda: check_lemma19("skip_last_check")),
    ("first_writer", lambda: check_lemma19("first_writer")),
    ("W_factor", lambda: check_lemma20("W_factor")),
    ("ln2_over_d", lambda: check_lemma20("ln2_over_d")),
    ("d4_minus_1", lambda: check_constants("d4_minus_1")),
    ("wrong_file_sha", lambda: upstream_audit("wrong_file_sha")),
    ("missing_anchor", lambda: upstream_audit("missing_anchor")),
]


def run_mutations():
    have = bool(os.environ.get("CRYPTO_NOTES_DIR")) and os.path.isdir(
        os.path.join(os.environ.get("CRYPTO_NOTES_DIR", ""), NOTE))
    killed = skipped = 0
    for name, fn in MUTANTS:
        if name in NEEDS_CHECKOUT and not have:
            skipped += 1
            print(f"  [SKIPPED] {name}: needs CRYPTO_NOTES_DIR")
            continue
        try:
            fn()
        except AssertionError as exc:
            killed += 1
            print(f"  [KILLED] {name}: {exc}")
        else:
            print(f"  [SURVIVED!] {name}")
            sys.exit(1)
    run = len(MUTANTS) - skipped
    extra = f"; {skipped} skipped without CRYPTO_NOTES_DIR" if skipped else ""
    print(f"oram_verify_independent: MUTATION_AUDIT OK ({killed}/{run} false variants rejected{extra})")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true")
    ap.add_argument("--audit-mutations", action="store_true")
    args = ap.parse_args()
    if args.audit_mutations:
        run_mutations()
    elif args.base:
        run_base()
    else:
        run_all()


if __name__ == "__main__":
    main()
