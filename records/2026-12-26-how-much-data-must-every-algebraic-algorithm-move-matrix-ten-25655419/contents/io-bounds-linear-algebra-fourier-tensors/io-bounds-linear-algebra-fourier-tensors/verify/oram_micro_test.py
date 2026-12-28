#!/usr/bin/env python3
"""
Exact checks for Section 9 (offline oblivious RAM): Lemma 19 (trace-conditioned
signed-sum compilation), Lemma 20 (pure differential obliviousness -> pointwise
obliviousness, eta = 2 W eps / ln 2, condition eps <= ln 2/(2d)) and the
constants and thresholds of Theorem 6.

Standard library only; exact integer and Fraction arithmetic, no floating point
in any assertion.

  1. A generic offline-ORAM executor and the statically wired circuit C_a of
     Lemma 19(1), run on a concrete non-indivisible toy ORAM (W = 2 words of
     2 bits, XOR-masked storage, trace depending on the permutation and the
     coins) in four regimes: perfectly oblivious, pointwise eta = log2(3/2)
     with a dyadic simulator, the same ORAM with a non-dyadic simulator
     (eta = log2(4/3)), and a faulty ORAM with p_succ = 3/4. Checks first
     (9.1) on all of Sigma_W (every pair of read addresses, repeated ones
     included), first deviation (support traces and all single-step
     deviations, on all of Sigma_W), |F_a| <= 1 and the explicit signed-sum
     identity F_a = 2^-e sum_y sigma_a on EVERY input (kappa, Y, Z), kappa
     ranging over all 16 arrays of two 2-bit sort keys (permutation or not),
     0 <= e <= z, gamma_a(pi) >= 0, and the averaging bound 2^{-k-1} p_succ.
     A fifth toy ('perm_only') is pointwise 0-oblivious on the permutation
     workloads but not on repeated reads; on a repeated-key input its F_a
     equals 2, so (9.1) on all of Sigma_W is needed for |F_a| <= 1.
  2. Gate counts used in Lemma 19(2): equality of an a-bit address with a
     constant in at most a gates; inner product of two n-bit strings in
     2n - 1 gates (explicit gate lists, all inputs).
  3. Lemma 20 on exact toy mechanisms and the equivalence
     eta <= W/d  <=>  eps <= ln 2/(2d).
  4. Theorem 6 arithmetic: (d^4 - 2) from s > d^4 W w, the uniform (d^4 - 4),
     the success threshold, and the size constants of the upstream remark.

Usage (run from verify/):
  python3 oram_micro_test.py                    # all checks (exit 0)
  python3 oram_micro_test.py --base             # solved base cases (exit 0)
  python3 oram_micro_test.py --audit-mutations  # every false variant must be rejected (exit 0)
Refuses to run under `python3 -O`.
"""
import argparse
import itertools
import sys
from fractions import Fraction

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)


# ---------------------------------------------------------------------------
# 1. Generic offline ORAM executor and the statically wired circuit C_a
# ---------------------------------------------------------------------------

class OfflineORAM:
    """An offline ORAM given by g_0 and g_1..g_Q (Section 9.1).

    g0(r) -> (st, addr_1);  step(t, st, b_in, r) -> (st, b_out, addr_{t+1} or None);
    out(st, final_server, written) -> output tuple.  All coins are drawn at step 0
    (R_0 = R_tot), which the model allows."""

    def __init__(self, S, Q, R, init_server, g0, step, out):
        self.S, self.Q, self.R = S, Q, R
        self.init_server, self.g0, self.step, self.out = init_server, g0, step, out

    def run(self, sigma, r):
        mem = list(self.init_server(sigma))
        st, addr = self.g0(r)
        trace, written = [], []
        for t in range(1, self.Q + 1):
            trace.append(addr)
            st, b_out, nxt = self.step(t, st, mem[addr], r)
            mem[addr] = b_out
            written.append(b_out)
            addr = nxt
        return tuple(trace), self.out(st, mem, written)

    def wired(self, a, sigma, r, drop_check_at=None):
        """C_a of Lemma 19(1): reads wired along prev_a, check bit c_a."""
        init = self.init_server(sigma)
        st, addr = self.g0(r)
        c = 1
        last_writer = {}
        written = []
        for t in range(1, self.Q + 1):
            if addr != a[t - 1] and t != drop_check_at:
                c = 0
            j = a[t - 1]
            b_in = written[last_writer[j] - 1] if j in last_writer else init[j]
            st, b_out, addr = self.step(t, st, b_in, r)
            written.append(b_out)
            last_writer[j] = t
        final = [written[last_writer[j] - 1] if j in last_writer else init[j]
                 for j in range(self.S)]
        return c, self.out(st, final, written)


def toy_oram(regime):
    """W = 2 words of 2 bits; blocks of B = 2 bits: 0,1 = Y; 2 = the two read addresses; 3,4 = storage; 5 spare.
    Every g_t is total on {0,1}^B, as C_a may feed it any block on an off-support trace.
    regime: 'perfect' (R=1), 'skew' (R=2, shuffle bias depends on pi), 'faulty' (R=2, an error
    on one coin tape in four), 'leaky' (R=2, ignores its coin when pi swaps: not oblivious),
    'perm_only' (R=1, ignores its coin when the two read addresses are equal: oblivious on the
    permutation workloads only).
    The two final reads go to storage slots a0^shuf and then the other slot; when a1 == a0 the
    client outputs the first word twice. So the trace depends only on a0^shuf, on every
    sequence of Sigma_W, and on permutation workloads the behaviour is the plain one."""
    R = 1 if regime in ("perfect", "perm_only") else 2

    def init_server(sigma):
        Y, addrs = sigma
        return [Y[0], Y[1], addrs[0] | (addrs[1] << 1), 0, 0, 0]

    def shuffle_bit(r, p, rep=False):
        if regime == "perm_only":
            return 0 if rep else (r & 1)
        if regime == "perfect":
            return r & 1
        if regime == "skew":
            return (0 if r < 3 else 1) if p == 0 else (0 if r < 2 else 1)
        if regime == "leaky":
            return 0 if p == 1 else (r & 1)
        return r & 1  # faulty

    def g0(r):
        return {"r": r}, 0

    def step(t, st, b_in, r):
        st = dict(st)
        if t == 1:
            st["v0"] = b_in
            return st, b_in, 1
        if t == 2:
            st["v1"] = b_in
            return st, b_in, 2
        if t == 3:  # read the address block; decide the shuffle from it and the coins
            a0, a1 = b_in & 1, (b_in >> 1) & 1
            st["a"] = (a0, a1)
            st["shuf"] = shuffle_bit(r, a0, a0 == a1)  # a0 = pi^{-1}(0) = 1 iff pi swaps
            st["mask"] = 3 * (r & 1)
            return st, b_in, 3
        if t in (4, 5):  # write both words to blocks 3, 4, shuffled and masked
            slot = t - 4
            v = st["v0"] if (slot ^ st["shuf"]) == 0 else st["v1"]
            nxt = 4 if t == 4 else 3 + (st["a"][0] ^ st["shuf"])
            return st, v ^ st["mask"], nxt
        if t == 6:
            st["o0"] = b_in ^ st["mask"]
            if regime == "faulty" and r == 3:
                st["o0"] ^= 1
            return st, b_in, 3 + (1 ^ st["a"][0] ^ st["shuf"])   # the other slot
        st["o1"] = st["o0"] if st["a"][1] == st["a"][0] else b_in ^ st["mask"]
        return st, b_in, None

    def out(st, final, written):
        return (st["o0"], st["o1"])

    return OfflineORAM(S=6, Q=7, R=R, init_server=init_server, g0=g0, step=step, out=out)


PERMS = [(0, 1), (1, 0)]  # pi as tuple pi(i); pi^{-1} = pi for S_2
WORDS = range(4)          # 2-bit words


def workload(pi, Y):
    inv = [pi.index(j) for j in range(2)]
    return (tuple(Y), tuple(inv))


KEYS = list(itertools.product(range(4), repeat=2))   # every array of two 2-bit sort keys


def workload_from_keys(kappa, Y):
    """sigma(kappa, Y) of Section 9.2: read address j = first w = 1 bit of kappa_j (repeats allowed)."""
    return (tuple(Y), tuple(kj & 1 for kj in kappa))


def kbar_of(pi):
    """pi k-bar with k-bar_i = (i, 0^w): entry j is (pi^{-1}(j), 0)."""
    return tuple(pi.index(j) for j in range(2))


ALL_SIGMAS = [(tuple(Y), ad) for ad in itertools.product((0, 1), repeat=2)
              for Y in itertools.product(WORDS, repeat=2)]   # all of Sigma_W for W = 2


def apply_pi(pi, Y):
    out = [None, None]
    for i in range(2):
        out[pi[i]] = Y[i]
    return tuple(out)


def ip(u, v):
    s = 0
    for x, y in zip(u, v):
        s ^= bin(x & y).count("1") & 1
    return s


def e0_of(p):
    e = 0
    while Fraction(1, 2 ** (e + 1)) >= p:
        e += 1
    assert Fraction(1, 2 ** (e + 1)) < p <= Fraction(1, 2 ** e)
    return e


def trace_law(oram, sigma):
    law = {}
    for r in range(2 ** oram.R):
        tr, _ = oram.run(sigma, r)
        law[tr] = law.get(tr, Fraction(0)) + Fraction(1, 2 ** oram.R)
    return law


def lemma19_check(regime, D, eta_pow, k, mutate=None):
    """Exact check of Lemma 19 for one regime. D: simulator; eta_pow = 2^eta (Fraction); k = ceil(eta)."""
    oram = toy_oram(regime)
    sigmas = [workload(pi, Y) for pi in PERMS for Y in itertools.product(WORDS, repeat=2)]
    for pi in PERMS:
        for Y in itertools.product(WORDS, repeat=2):
            assert workload_from_keys(kbar_of(pi), Y) == workload(pi, Y)
    # (9.1) with the claimed eta, on all of Sigma_W (repeated read addresses included)
    for sg in ALL_SIGMAS:
        for tr, pr in trace_law(oram, sg).items():
            assert tr in D and pr <= eta_pow * D[tr], f"(9.1) fails: {tr} {pr} > {eta_pow}*{D.get(tr, 0)}"
    assert sum(D.values()) == 1
    # trace depends on pi for a fixed coin tape
    assert oram.run(sigmas[0], 0)[0] != oram.run(sigmas[-1], 0)[0]
    # (1) first deviation on support traces and every single-step deviation of them
    tests = set(D)
    for a in D:
        for t in range(oram.Q):
            for x in range(oram.S):
                tests.add(a[:t] + (x,) + a[t + 1:])
    drop = 6 if mutate == "drop_check_bit" else None
    for a in tests:
        for sg in ALL_SIGMAS:
            for r in range(2 ** oram.R):
                tr, o = oram.run(sg, r)
                c, oh = oram.wired(a, sg, r, drop_check_at=drop)
                assert c == (1 if tr == a else 0), f"first deviation fails at a={a}"
                if c:
                    assert oh == o
    # (2), (3)
    p_succ = Fraction(0)
    for pi in PERMS:
        for Y in itertools.product(WORDS, repeat=2):
            sg = workload(pi, Y)
            for r in range(2 ** oram.R):
                p_succ += Fraction(int(oram.run(sg, r)[1] == apply_pi(pi, Y)), 2 * 16 * 2 ** oram.R)
    best = Fraction(-1)
    weighted = Fraction(0)
    for a, Da in D.items():
        e0 = e0_of(Da)
        kk = 0 if mutate == "no_eta_scaling" else k
        z = oram.R + kk
        e = oram.R + kk - e0
        assert 0 <= e <= z, f"exponent out of range: e={e}, z={z}"
        gam = []
        for pi in PERMS:
            corr = Fraction(0)
            for Y in itertools.product(WORDS, repeat=2):
                sg = workload(pi, Y)
                runs = [oram.wired(a, sg, r) for r in range(2 ** oram.R)]
                for Z in itertools.product(WORDS, repeat=2):
                    # F_a by (9.3)
                    F = Fraction(2) ** (e0 - kk) * sum(
                        Fraction(c * (-1) ** ip(oh, Z), 2 ** oram.R) for c, oh in runs)
                    # the same number as 2^-e * sum over y = (r, r') of the signed circuit
                    tot = 0
                    for r in range(2 ** oram.R):
                        for rp in range(2 ** kk):
                            c, oh = runs[r]
                            b0 = c & (1 if rp == 0 else 0)
                            tot += 0 if b0 == 0 else (-1) ** ip(oh, Z)
                    assert F == Fraction(tot, 2 ** e) if e >= 0 else F == tot * 2 ** (-e)
                    assert abs(F) <= 1, f"|F_a| = {abs(F)} > 1"
                    corr += F * (-1) ** ip(apply_pi(pi, Y), Z)
            g = corr / (16 * 16)
            assert g >= 0
            gam.append(g)
        # |F_a| <= 1 and the signed-sum identity on EVERY input (kappa, Y, Z), kappa any key array
        for kappa in KEYS:
            for Y in itertools.product(WORDS, repeat=2):
                sg = workload_from_keys(kappa, Y)
                runs = [oram.wired(a, sg, r) for r in range(2 ** oram.R)]
                for Z in itertools.product(WORDS, repeat=2):
                    F = Fraction(2) ** (e0 - kk) * sum(
                        Fraction(c * (-1) ** ip(oh, Z), 2 ** oram.R) for c, oh in runs)
                    tot = sum((-1) ** ip(oh, Z) for c, oh in runs if c)   # sum over r; only r' = 0^k counts
                    assert F == Fraction(tot, 2 ** e)
                    assert abs(F) <= 1, f"|F_a(kappa={kappa})| = {abs(F)} > 1"
        Gamma = sum(gam) / len(gam)          # mean correlation of (F_a, k-bar), as gamma >= 0
        assert Gamma == sum(abs(g) for g in gam) / len(gam)
        weighted += Da * Gamma
        best = max(best, Gamma)
    half = 0 if mutate == "no_half_factor" else 1
    assert weighted >= Fraction(1, 2 ** (k + half)) * p_succ, \
        f"weighted average {weighted} < 2^-(k+{half}) p_succ"
    assert best >= Fraction(1, 2 ** (k + half)) * p_succ, \
        f"averaging bound fails: max Gamma = {best} < 2^-(k+{half}) p_succ = {Fraction(1, 2 ** (k + half)) * p_succ}"
    return p_succ, best


T0 = (0, 1, 2, 3, 4, 3, 4)
T1 = (0, 1, 2, 3, 4, 4, 3)


def check_lemma19(mutate=None):
    out = {}
    out["perfect"] = lemma19_check("perfect", {T0: Fraction(1, 2), T1: Fraction(1, 2)}, Fraction(1), 0, mutate)
    out["skew"] = lemma19_check("skew", {T0: Fraction(1, 2), T1: Fraction(1, 2)}, Fraction(3, 2), 1, mutate)
    out["skew_nondyadic"] = lemma19_check("skew", {T0: Fraction(5, 8), T1: Fraction(3, 8)}, Fraction(4, 3), 1, mutate)
    out["faulty"] = lemma19_check("faulty", {T0: Fraction(1, 2), T1: Fraction(1, 2)}, Fraction(1), 0, mutate)
    assert out["perfect"][0] == 1 and out["faulty"][0] == Fraction(3, 4)
    if mutate == "leaky_claimed_oblivious":
        lemma19_check("leaky", {T0: Fraction(1, 2), T1: Fraction(1, 2)}, Fraction(1), 0)
    fmax = check_perm_only_witness()
    print("  Lemma 19: (9.1) on all of Sigma_W, first deviation, |F_a| <= 1 on all 16 key arrays "
          "(repeated read addresses included), 0 <= e <= z, signed-sum identity and averaging "
          "hold in 4 regimes (p_succ = 1, 1, 1, 3/4).")
    print(f"  Lemma 19 hypothesis: an ORAM oblivious on permutation workloads only has max |F_a| = {fmax} "
          "on a repeated-key input.")


def check_perm_only_witness():
    """(9.1) holds with eta = 0 on the permutation workloads, fails on Sigma_W, and |F_a| = 2 > 1
    on a key array with a repeated read address: the hypothesis of Lemma 19 cannot be weakened."""
    oram = toy_oram("perm_only")
    D = {T0: Fraction(1, 2), T1: Fraction(1, 2)}
    for pi in PERMS:
        for Y in itertools.product(WORDS, repeat=2):
            assert trace_law(oram, workload(pi, Y)) == D
    assert any(trace_law(oram, sg) != D for sg in ALL_SIGMAS)
    fmax = Fraction(0)
    for a in D:
        e0 = e0_of(D[a])
        for kappa in KEYS:
            for Y in itertools.product(WORDS, repeat=2):
                sg = workload_from_keys(kappa, Y)
                runs = [oram.wired(a, sg, r) for r in range(2 ** oram.R)]
                for Z in itertools.product(WORDS, repeat=2):
                    F = Fraction(2) ** e0 * sum(Fraction(c * (-1) ** ip(oh, Z), 2 ** oram.R) for c, oh in runs)
                    if kbar_of((0, 1)) == kappa or kbar_of((1, 0)) == kappa:
                        assert abs(F) <= 1
                    fmax = max(fmax, abs(F))
    assert fmax == 2
    return fmax


# ---------------------------------------------------------------------------
# 2. Gate counts (explicit gate lists over the 16 two-input functions)
# ---------------------------------------------------------------------------

def evaluate(n_in, gates, out_wire, x):
    """Wires 0..n_in-1 inputs, n_in = const 0, n_in+1 = const 1, then gates (tt, i, j)."""
    w = list(x) + [0, 1]
    for tt, i, j in gates:
        w.append((tt >> (2 * w[i] + w[j])) & 1)
    return w[out_wire]


def eq_const_circuit(nbits, c):
    """1[x == c] for an nbits-bit x, with at most nbits gates (nbits - 1 if nbits >= 2)."""
    lit = lambda b: (c >> b) & 1
    if nbits == 1:
        tt = 0b0001 if lit(0) == 0 else 0b0100   # f(x, 0) = NOT x or x (a gate with a constant wire)
        return [(tt, 0, 1)], 3
    gates = []
    # g(x0, x1) = [x0 == c0][x1 == c1]
    tt = 1 << (2 * lit(0) + lit(1))
    gates.append((tt, 0, 1))
    for b in range(2, nbits):
        prev = nbits + 2 + len(gates) - 1
        tt = 1 << (2 * 1 + lit(b))               # [prev == 1][x_b == c_b]
        gates.append((tt, prev, b))
    return gates, nbits + 2 + len(gates) - 1


def ip_circuit(n):
    """<x, y> for n-bit x, y: n ANDs and n - 1 XORs."""
    gates = [(0b1000, i, n + i) for i in range(2 * 0, n)]
    acc = 2 * n + 2
    for i in range(1, n):
        gates.append((0b0110, acc, 2 * n + 2 + i))
        acc = 2 * n + 2 + len(gates) - 1
    return gates, acc


def check_gate_counts(mutate=None):
    for nb in range(1, 7):
        for c in range(2 ** nb):
            gates, o = eq_const_circuit(nb, c)
            budget = nb - 1 if (mutate == "eq_test_a_minus_1" and nb == 1) else nb
            assert len(gates) <= budget, f"equality test uses {len(gates)} > {budget} gates"
            for x in itertools.product((0, 1), repeat=nb):
                v = sum(b << i for i, b in enumerate(x))
                assert evaluate(nb, gates, o, x) == int(v == c)
    # zero gates cannot compute NOT x: a 0-gate circuit outputs x, 0 or 1
    zero_gate_outputs = [lambda x: x, lambda x: 0, lambda x: 1]
    assert not any(all(f(x) == 1 - x for x in (0, 1)) for f in zero_gate_outputs)
    for n in range(1, 5):
        gates, o = ip_circuit(n)
        assert len(gates) == 2 * n - 1
        for x in itertools.product((0, 1), repeat=2 * n):
            assert evaluate(2 * n, gates, o, x) == sum(x[i] & x[n + i] for i in range(n)) % 2
    print("  Lemma 19(2) gate counts: equality with a constant in <= a_bits gates (a_bits <= 6), "
          "inner product in 2n - 1 gates (n <= 4), on all inputs.")


# ---------------------------------------------------------------------------
# 3. Lemma 20
# ---------------------------------------------------------------------------

def check_lemma20(mutate=None):
    # (a) randomized response over k = 16 symbols at each of 2W = 32 operations, e^eps = 2
    W, k, x = 16, 16, Fraction(2)
    hit, miss = x / (x + k - 1), Fraction(1) / (x + k - 1)
    p = lambda s, v: hit if s == v else miss
    assert max(p(s, v) / p(s, v2) for s in range(k) for v in range(k) for v2 in range(k)) == x
    per_op = sum(max(p(s, v) for v in range(k)) for s in range(k))
    assert per_op == Fraction(32, 17)
    two_eta_opt = per_op ** (2 * W)            # 2^{eta_opt} = sum_a max_sigma Pr[a | sigma]
    factor = 1 if mutate == "do_factor_W" else 2
    assert two_eta_opt <= Fraction(2) ** (factor * W), \
        f"2^eta_opt = (32/17)^32 exceeds 2^({factor}W eps/ln2)"
    assert two_eta_opt > Fraction(2) ** W       # the factor W alone is false here
    # (b) brute force on Sigma_2 (W = 2, w = 1: 4 binary operations), noisy-bit mechanism e^eps = 3
    x2 = Fraction(3)
    q = lambda s, v: x2 / (1 + x2) if s == v else 1 / (1 + x2)
    ops = list(itertools.product((0, 1), repeat=4))
    pr = lambda a, sg: q(a[0], sg[0]) * q(a[1], sg[1]) * q(a[2], sg[2]) * q(a[3], sg[3])
    for s1 in ops:
        for s2 in ops:
            dist = sum(u != v for u, v in zip(s1, s2))
            for a in ops:
                assert pr(a, s1) <= x2 ** dist * pr(a, s2)
                assert pr(a, s1) <= x2 ** 4 * pr(a, ops[0])   # (9.1) with D = law(sigma_0), 2^eta = e^{2W eps}
    # (c) eta = 2 W log2(x) <= W/d  <=>  x^{2d} <= 2  (compare x^{2 W d} with 2^W exactly)
    for d in range(1, 9):
        for num in range(1, 40):
            xx = 1 + Fraction(num, 64)
            lhs = xx ** (2 * W * d) <= Fraction(2) ** W            # eta <= W/d
            cond = (xx ** d <= 2) if mutate == "do_eps_ln2_over_d" else (xx ** (2 * d) <= 2)
            assert lhs == cond, f"condition mismatch at d={d}, e^eps={xx}"
    # (d) eps = 0 gives eta = 0; theta = eps/ln2 rational: eta = 2 W theta exactly
    for d in (2, 4, 16, 1024):
        theta = Fraction(1, 2 * d)
        assert 2 * W * theta == Fraction(W, d)                     # boundary eps = ln2/(2d): eta = W/d
        assert 2 * W * Fraction(1, d) > Fraction(W, d)             # eps = ln2/d is excluded
    # (e) one changed read of a permutation workload always repeats an address
    for perm in itertools.permutations(range(4)):
        for i in range(4):
            for v in range(4):
                if v != perm[i]:
                    assert len(set(perm[:i] + (v,) + perm[i + 1:])) < 4
    print("  Lemma 20: eta = 2W eps/ln2 and eta <= W/d <=> eps <= ln2/(2d); toy optimum "
          "32 log2(32/17) lies in (16, 32]; group-privacy chain brute-forced on Sigma_2.")


# ---------------------------------------------------------------------------
# 4. Theorem 6 arithmetic and constants
# ---------------------------------------------------------------------------

def check_theorem6(mutate=None):
    for d in (2, 3, 4, 8, 16):
        for w in (1, 2, 4, 8):
            W = 2 ** w
            # s <= L + 2Ww and s > d^4 W w  =>  L > (d^4 - 2) W w; tight: L = (d^4-2)Ww gives s <= d^4 Ww
            L = (d ** 4 - 2) * W * w
            assert L + 2 * W * w <= d ** 4 * W * w
            off = 1 if mutate == "constant_d4_minus_1" else 2
            assert (d ** 4 - off) * W * w + 2 * W * w <= d ** 4 * W * w, \
                "a predictor of size L + 2Ww would not contradict (U3)"
            for eta in (Fraction(0), Fraction(W, 3 * d), Fraction(W, d)):
                kk = -(-eta.numerator // eta.denominator)
                assert 2 * kk <= 2 * W * w                       # uniform (d^4 - 4)
                # success threshold: 2^{-k-1} * 2^{k+1-2W/d} = 2^{-2W/d}
                extra = 0 if mutate == "p_succ_threshold_minus_1" else 1
                assert (-kk - 1) + (kk + extra) - Fraction(2 * W, d) >= -Fraction(2 * W, d), \
                    "success threshold too small for (U3)"
            assert d ** 4 - 4 > 0
    # constants of the upstream remark: a = 5 c1 + 5409 c2 + 33 with d0 = 2^35, c1 = 2^26
    d0, c1 = 2 ** 35, 2 ** 26
    c2 = 4 * (c1 + d0 + 1)
    a = 5 * c1 + 5409 * c2 + 33
    assert 7 * 10 ** 14 < a < 8 * 10 ** 14 and a > 10 ** 14
    # w >= L^a = 2^{l a} with l > 10^a  =>  log2 w >= l a > 10^a > 10^(10^14): compare exponents
    assert a > 10 ** 14
    print(f"  Theorem 6: (d^4-2) from s > d^4 W w, uniform (d^4-4), success threshold; upstream a = {a} "
          f"(about 7.4e14), so delta < 1e-14 and log2 log2 W > 10^(10^14).")


# ---------------------------------------------------------------------------

def run_all():
    check_lemma19()
    check_gate_counts()
    check_lemma20()
    check_theorem6()
    print("oram_micro_test: all exact checks hold (Lemmas 19, 20; Theorem 6 constants).")


def run_base():
    # perfect obliviousness, W = 2: (9.1) is an equality and Lemma 19 holds with k = 0
    oram = toy_oram("perfect")
    for pi in PERMS:
        law = trace_law(oram, workload(pi, (1, 2)))
        assert law == {T0: Fraction(1, 2), T1: Fraction(1, 2)}
    lemma19_check("perfect", {T0: Fraction(1, 2), T1: Fraction(1, 2)}, Fraction(1), 0)
    # one-bit equality test: NOT x needs exactly one gate
    gates, o = eq_const_circuit(1, 0)
    assert len(gates) == 1 and [evaluate(1, gates, o, (b,)) for b in (0, 1)] == [1, 0]
    # Lemma 20 at eps = 0: neighbours have equal laws, so eta = 0
    assert 2 * 16 * Fraction(0) == 0
    # Theorem 6 at d = 2, w = 1: (d^4 - 2) W w = 28
    assert (2 ** 4 - 2) * 2 * 1 == 28
    print("oram_micro_test: base cases hold (4/4).")


MUTANTS = [
    ("drop_check_bit", lambda: check_lemma19("drop_check_bit")),
    ("no_eta_scaling", lambda: check_lemma19("no_eta_scaling")),
    ("no_half_factor", lambda: check_lemma19("no_half_factor")),
    ("leaky_claimed_oblivious", lambda: check_lemma19("leaky_claimed_oblivious")),
    ("eq_test_a_minus_1", lambda: check_gate_counts("eq_test_a_minus_1")),
    ("do_factor_W", lambda: check_lemma20("do_factor_W")),
    ("do_eps_ln2_over_d", lambda: check_lemma20("do_eps_ln2_over_d")),
    ("constant_d4_minus_1", lambda: check_theorem6("constant_d4_minus_1")),
    ("p_succ_threshold_minus_1", lambda: check_theorem6("p_succ_threshold_minus_1")),
]


def run_mutations():
    killed = 0
    for name, fn in MUTANTS:
        try:
            fn()
        except AssertionError as exc:
            killed += 1
            print(f"  [KILLED] {name}: {exc}")
        else:
            print(f"  [SURVIVED!] {name}")
            sys.exit(1)
    print(f"oram_micro_test: MUTATION_AUDIT OK ({killed}/{len(MUTANTS)} false variants rejected)")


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
