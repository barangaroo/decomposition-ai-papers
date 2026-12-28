#!/usr/bin/env python3
"""Stress file: tries to break the statements of the paper on finite cases.

Independent of micro_test.py, verifier_exact.py and verify_cleanroom.py (no shared code).
  1. Independent recomputation: Gowers U^3 norms by the literal cube average (not via Weyl
     moments); P_alpha(|CCZ_d>) by brute force over all Weyl operators; the constants c_d.
  2. Random tests: Theorem 1 for groups that are not Clifford-equivalent to single-qudit
     measurements, Theorem 2(1) for random controlled Clifford circuits (r = 2, 3; d = 2, 3, 4,
     and a mixed register), Theorem 4 (triangle inequality, continuity), Theorem 5 (1)-(2).
  3. Boundary and excluded cases: equality cases, the order alpha = 3/2 where the bound fails.
  4. Mutations: deliberately false variants that must be rejected.
  5. The -O refusal of every script in this folder.
Double-precision arithmetic with explicit tolerances (1e-9 relative); exact checks use Fraction.
Run without -O:  python3 stress.py   (needs numpy)
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Run python3 without -O.")

import itertools
import math
import os
import subprocess
import sys
from fractions import Fraction

import numpy as np

RNG = np.random.default_rng(20261226)
TOL = 1e-9
CHECKS = 0


def check(cond, msg):
    global CHECKS
    assert cond, msg
    CHECKS += 1


# ---------------------------------------------------------------- Weyl moments
def weyl_abs(psi, dims):
    """|<psi| X^a Z^b |psi>| for all (a, b); psi has shape dims. Returns array of shape dims+dims."""
    psi = np.asarray(psi, dtype=complex).reshape(dims)
    out = np.empty(tuple(dims) + tuple(dims))
    for a in itertools.product(*[range(d) for d in dims]):
        shifted = np.roll(psi, shift=[-x for x in a], axis=tuple(range(len(dims))))  # psi(x + a)
        g = np.conj(shifted) * psi
        # sum_x g(x) omega^{b.x}  = D * ifftn(g)
        out[a] = np.abs(np.fft.ifftn(g) * g.size)
    return out


def P(psi, dims, alpha):
    D = int(np.prod(dims))
    return float(np.sum(weyl_abs(psi, dims) ** (2 * alpha)) / D)


def wnorm(v, dims, alpha):
    D = int(np.prod(dims))
    return float((np.sum(weyl_abs(v, dims) ** (2 * alpha)) / D) ** (1 / (4 * alpha)))


def rand_state(D):
    v = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
    return v / np.linalg.norm(v)


# ---------------------------------------------------------------- Clifford generators
def op_on(dims, k, M):
    out = np.array([[1.0 + 0j]])
    for i, d in enumerate(dims):
        out = np.kron(out, M if i == k else np.eye(d))
    return out


def fourier(d):
    w = np.exp(2j * np.pi / d)
    return np.array([[w ** (x * y) for y in range(d)] for x in range(d)]) / math.sqrt(d)


def quad_phase(d):
    if d % 2 == 0:
        return np.diag([np.exp(1j * np.pi * x * x / d) for x in range(d)])
    inv2 = pow(2, -1, d)
    return np.diag([np.exp(2j * np.pi * inv2 * x * x / d) for x in range(d)])


def shift(d):
    return np.roll(np.eye(d), 1, axis=0)


def clock(d):
    return np.diag([np.exp(2j * np.pi * x / d) for x in range(d)])


def cz(dims, i, j):
    di, dj = dims[i], dims[j]
    assert di == dj
    diag = []
    for x in itertools.product(*[range(d) for d in dims]):
        diag.append(np.exp(2j * np.pi * x[i] * x[j] / di))
    return np.diag(diag)


def random_clifford(dims, length=12):
    D = int(np.prod(dims))
    U = np.eye(D, dtype=complex)
    for _ in range(length):
        k = int(RNG.integers(len(dims)))
        c = int(RNG.integers(5))
        d = dims[k]
        if c == 0:
            G = op_on(dims, k, fourier(d))
        elif c == 1:
            G = op_on(dims, k, quad_phase(d))
        elif c == 2:
            G = op_on(dims, k, shift(d))
        elif c == 3:
            G = op_on(dims, k, clock(d))
        else:
            others = [j for j in range(len(dims)) if j != k and dims[j] == d]
            if not others:
                G = op_on(dims, k, fourier(d))
            else:
                G = cz(dims, k, int(RNG.choice(others)))
        U = G @ U
    return U


def is_clifford(U, dims):
    """U W U^dag is a phase times a Weyl operator for the generators X_k, Z_k."""
    for k, d in enumerate(dims):
        for M in (shift(d), clock(d)):
            W = op_on(dims, k, M)
            C = U @ W @ U.conj().T
            D = C.shape[0]
            # a Weyl operator up to phase has exactly D entries of modulus 1, one per row
            mags = np.abs(C)
            if not (np.allclose(np.sort(mags, axis=1)[:, -1], 1.0, atol=1e-9) and np.allclose(mags.sum(axis=1), 1.0, atol=1e-9)):
                return False
    return True


def controlled(Us):
    D = Us[0].shape[0]
    r = len(Us)
    V = np.zeros((r * D, r * D), dtype=complex)
    for j, U in enumerate(Us):
        V[j * D:(j + 1) * D, j * D:(j + 1) * D] = U
    return V


# ---------------------------------------------------------------- 1. independent recomputation
def u3_brute(fvals, elems, add):
    n = len(elems)
    idx = {e: i for i, e in enumerate(elems)}
    total = 0j
    for x in elems:
        for h1 in elems:
            for h2 in elems:
                for h3 in elems:
                    prod = 1 + 0j
                    for w in itertools.product((0, 1), repeat=3):
                        y = x
                        for bit, h in zip(w, (h1, h2, h3)):
                            if bit:
                                y = add(y, h)
                        val = fvals[idx[y]]
                        prod *= np.conj(val) if sum(w) % 2 else val
                    total += prod
    total /= n ** 4
    assert abs(total.imag) < 1e-9 and total.real > -1e-12
    return max(total.real, 0.0) ** (1 / 8)


def group(dims):
    elems = list(itertools.product(*[range(d) for d in dims]))
    add = lambda a, b: tuple((x + y) % d for x, y, d in zip(a, b, dims))
    return elems, add


def recompute():
    # U^3 identity ||f||_{U^3} = ||v_f||_{W,4}, cube average vs Weyl moments
    for dims in ((4,), (2, 2), (6,), (2, 3), (8,), (4, 2)):
        elems, add = group(dims)
        G = len(elems)
        for _ in range(2):
            f = RNG.standard_normal(G) + 1j * RNG.standard_normal(G)
            u3 = u3_brute(f, elems, add)
            v = f / math.sqrt(G)
            check(abs(u3 - wnorm(v, dims, 2)) < 1e-9 * max(1, u3), f"U3 identity {dims}")
    # CCZ_d moments by brute force over all Weyl operators, against the closed forms
    for d in (2, 3, 4, 5, 6):
        w = np.exp(2j * np.pi / d)
        psi = np.array([w ** (x * y * z) for x in range(d) for y in range(d) for z in range(d)]) / d ** 1.5
        for alpha in (2, 3):
            val = P(psi, (d, d, d), alpha)
            if d == 2:
                exact = Fraction(1, 8) + Fraction(7, 2 ** (2 * alpha + 1))
            elif d in (3, 5):
                exact = Fraction(1, d ** 3) + Fraction(3 * (d - 1), d ** (2 * alpha)) + Fraction((d - 1) ** 3, d ** (3 * alpha))
            elif d == 4:
                exact = {2: Fraction(3, 32), 3: Fraction(209, 8192)}[alpha]
            else:
                p2 = Fraction(1, 8) + Fraction(7, 2 ** (2 * alpha + 1))
                p3 = Fraction(1, 27) + Fraction(6, 3 ** (2 * alpha)) + Fraction(8, 3 ** (3 * alpha))
                exact = p2 * p3
            check(abs(val - float(exact)) < 1e-12, f"CCZ_{d} alpha={alpha}: {val} vs {exact}")
    # constants c_d = log(1/P_2)/(3 log d), as printed in the paper
    P2 = {2: Fraction(11, 32), 3: Fraction(89, 729), 4: Fraction(3, 32), 5: Fraction(489, 15625),
          6: Fraction(11, 32) * Fraction(89, 729)}
    printed = {2: "0.5135", 3: "0.6381", 4: "0.5692", 5: "0.7175", 6: "0.5899"}
    for d, p in P2.items():
        c = math.log(1 / float(p)) / (3 * math.log(d))
        check(f"{c:.4f}" == printed[d], f"c_{d} = {c}")
    check(P2[6] == Fraction(979, 23328), "P_2(CCZ_6)")
    # c_p -> 1: p^3 P_2(CCZ_p) -> 5
    for p in (101, 1009, 10007):
        val = 1 + 3 * (p - 1) / p + (p - 1) ** 3 / p ** 3
        check(abs(val - 5) < 7.0 / p, "p^3 P_2 -> 5")


# ---------------------------------------------------------------- 2. random tests
def projectors_from_group(gens, D):
    """Joint eigenprojectors of the abelian group generated by commuting unitaries gens (no phases)."""
    elems = [np.eye(D, dtype=complex)]
    frontier = list(elems)
    while frontier:
        new = []
        for E in frontier:
            for g in gens:
                with np.errstate(all="ignore"):  # spurious BLAS flags on some numpy/macOS builds
                    F = g @ E
                assert np.isfinite(F).all()
                if not any(np.allclose(F, X) for X in elems):
                    elems.append(F)
                    new.append(F)
        frontier = new
    # joint eigenspaces via a random linear combination (commuting normal matrices)
    coeffs = RNG.standard_normal(len(gens)) + 1j * RNG.standard_normal(len(gens))
    M = sum(c * g for c, g in zip(coeffs, gens))
    vals, vecs = np.linalg.eig(M)
    groups = []
    for i, v in enumerate(vals):
        for gidx, (v0, ids) in enumerate(groups):
            if abs(v - v0) < 1e-7:
                ids.append(i)
                break
        else:
            groups.append((v, [i]))
    projs = []
    for _, ids in groups:
        B = vecs[:, ids]
        Q, _ = np.linalg.qr(B)
        projs.append(Q @ Q.conj().T)
    check(len(projs) == len(elems), f"number of eigenspaces {len(projs)} = |K| = {len(elems)}")
    check(np.allclose(sum(projs), np.eye(D), atol=1e-9), "projectors complete")
    return projs, len(elems)


def theorem1_tests():
    Z4, X4 = clock(4), shift(4)
    cases = [
        ((4,), [Z4 @ Z4]),
        ((4, 4), [np.kron(Z4 @ Z4, Z4 @ Z4), np.kron(X4 @ X4, X4 @ X4)]),
        ((2, 3), [np.kron(clock(2), clock(3))]),
        ((2, 2, 2), [np.kron(np.kron(clock(2), clock(2)), np.eye(2)), np.kron(np.kron(shift(2), shift(2)), np.eye(2))]),
    ]
    for dims, gens in cases:
        D = int(np.prod(dims))
        projs, r = projectors_from_group(gens, D)
        for alpha in (2, 3):
            for _ in range(6):
                psi = rand_state(D)
                if RNG.random() < 0.3:  # partial support
                    psi = projs[0] @ psi + projs[-1] @ psi
                    psi = psi / np.linalg.norm(psi)
                rhs = 0.0
                for Pi in projs:
                    comp = Pi @ psi
                    p = float(np.vdot(comp, comp).real)
                    if p > 1e-14:
                        rhs += p * P(comp / math.sqrt(p), dims, alpha) ** (1 / (2 * alpha))
                lhs = P(psi, dims, alpha)
                check(lhs <= rhs ** (2 * alpha) * (1 + TOL), f"Theorem 1 {dims} alpha={alpha}: {lhs} > {rhs ** (2 * alpha)}")


def theorem2_tests():
    configs = [(2, (2, 2)), (3, (2, 2)), (2, (3, 3)), (2, (4,)), (3, (3,)), (2, (2, 3)), (2, (4, 2))]
    for r, tdims in configs:
        D = int(np.prod(tdims))
        Us = [random_clifford(list(tdims)) for _ in range(r)]
        for U in Us:
            check(is_clifford(U, list(tdims)), "random word is Clifford")
        V = controlled(Us)
        dims = (r,) + tdims
        for alpha in (2, 3):
            for _ in range(5):
                psi = rand_state(r * D)
                pin, pout = P(psi, dims, alpha), P(V @ psi, dims, alpha)
                check(pin <= r ** (2 * alpha - 1) * pout * (1 + TOL), f"Theorem 2(1) r={r} {tdims} alpha={alpha}")
                check(pout <= r ** (2 * alpha - 1) * pin * (1 + TOL), "Theorem 2(1) for V^dagger")
            # stabilizer input |+>|0>: the controlled gate can create at most the capacity
            plus = np.zeros(r * D, dtype=complex)
            for j in range(r):
                plus[j * D] = 1 / math.sqrt(r)
            check(P(V @ plus, dims, alpha) >= r ** (1 - 2 * alpha) * (1 - TOL), "capacity on stabilizer input")


def controlled_hadamard_P(m, alpha):
    dim = 2 ** m
    s0 = np.zeros(dim, dtype=complex)
    s0[0] = 1
    s1 = np.full(dim, 2 ** (-m / 2), dtype=complex)
    psi = np.concatenate([s0, s1]) / math.sqrt(2)
    return P(psi, (2,) * (m + 1), alpha)


def attainment_and_excluded():
    # alpha = 2, 3: P(V_m Psi_m) -> 2^{1-2 alpha}, approached from above
    prev = None
    for m in range(1, 9):
        p2 = controlled_hadamard_P(m, 2)
        check(p2 >= 1 / 8 * (1 - TOL), "never below the capacity value")
        if prev is not None:
            check(p2 <= prev + TOL, "decreasing in m")
        prev = p2
    check(abs(controlled_hadamard_P(4, 2) - 23 / 128) < 1e-12, "P_2 = 23/128 at m = 4")
    check(controlled_hadamard_P(8, 2) < 1 / 8 * 1.07, "within 7% of 1/8 at m = 8")
    check(controlled_hadamard_P(8, 3) < 1 / 32 * 1.08, "within 8% of 1/32 at m = 8")
    # alpha = 1/2: M_{1/2} grows at least like (m log 2 - log(2)/(1/2)) (Theorem 2(2a))
    for m in (4, 6, 8):
        M = math.log(controlled_hadamard_P(m, 0.5)) / 0.5
        check(M >= m * math.log(2) - 2 * math.log(2) - 1e-9, "alpha=1/2 growth")
    # alpha = 3/2 (excluded order): Lemma 4 witness, exact, and the bound P <= r^{2a-1} P(V .) fails
    S4 = sum((-1) ** k * math.comb(4, k) * abs(4 - 2 * k) ** 3 for k in range(5))
    check(S4 == 64, "S_4^+(3/2) = 64")
    Dsum = sum((-1) ** k * math.comb(4, k) * (2 + Fraction(1, 4) * (4 - 2 * k)) ** 3 for k in range(5))
    check(Dsum == 0, "D_4(eps, 3/2) = 0")
    eps = 0.25
    L = 4
    phi = np.zeros(2 ** L, dtype=complex)
    phi[0] = 1
    phi[2 ** L - 1] = 1
    for j in range(L):
        phi[2 ** j] = math.sqrt(eps)
    phi /= np.linalg.norm(phi)
    cz_diag = np.array([(-1) ** (((x >> (L - 1)) & 1) * ((x >> (L - 2)) & 1)) for x in range(2 ** L)])
    Cphi = cz_diag * phi
    A0 = P(phi, (2,) * L, 1.5)
    # A1 = 2^-L sum_W |<phi| W C |phi>|^{2 alpha}
    A1 = 0.0
    psi_r = np.asarray(phi).reshape((2,) * L)
    cphi_r = np.asarray(Cphi).reshape((2,) * L)
    for a in itertools.product(range(2), repeat=L):
        sh = np.roll(psi_r, shift=[-x for x in a], axis=tuple(range(L)))
        g = np.conj(sh) * cphi_r
        A1 += float(np.sum(np.abs(np.fft.ifftn(g) * g.size) ** 3))
    A1 /= 2 ** L
    exact_gap = (eps ** 3 * S4 - 0) / (2 ** L * (2 + L * eps) ** 3)
    check(abs((A1 - A0) - exact_gap) < 1e-12, f"Lemma 4(1) at alpha=3/2: {A1 - A0} vs {exact_gap}")
    check(A1 > A0, "A_1 > A_0 at alpha = 3/2")
    # smallest B with 2^{-3} A1^B > 2^{2} A0^B (bound with r = 2, alpha = 3/2 fails):
    B = math.ceil(math.log(2 ** 5) / math.log(A1 / A0)) + 1
    check(2 ** -3 * A1 ** B > 2 ** 2 * A0 ** B, "bound fails at alpha = 3/2 for large B")
    # direct check at B = 1 of P(Psi_B) >= 2^{-2 alpha} A1^B (Theorem 2(2b), r = 2)
    Psi = np.concatenate([phi, Cphi]) / math.sqrt(2)
    check(P(Psi, (2,) * (L + 1), 1.5) >= 2 ** -3 * A1 * (1 - TOL), "Theorem 2(2b) lower bound, B = 1")
    return B


def theorem4_tests():
    for dims in ((2, 2), (3, 2), (4,), (2, 2, 2)):
        D = int(np.prod(dims))
        for alpha in (2, 3, 4):
            for _ in range(6):
                u = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
                v = RNG.standard_normal(D) + 1j * RNG.standard_normal(D)
                v *= RNG.random() * 3
                check(wnorm(u + v, dims, alpha) <= (wnorm(u, dims, alpha) + wnorm(v, dims, alpha)) * (1 + TOL), "triangle")
                check(wnorm(u, dims, alpha) <= np.linalg.norm(u) * (1 + TOL), "dominated by l2")
                psi, phi = u / np.linalg.norm(u), v / np.linalg.norm(v)
                delta = math.sqrt(max(0.0, 1 - abs(np.vdot(psi, phi)) ** 2))
                a = P(psi, dims, alpha) ** (1 / (4 * alpha))
                b = P(phi, dims, alpha) ** (1 / (4 * alpha))
                check(b <= math.sqrt(1 - delta ** 2) * a + delta + TOL, "continuity (sharp form)")
                check(abs(a - b) <= delta + TOL, "1-Lipschitz")
    # equality case: stabilizer states have norm = l2 norm
    s = np.zeros(4, dtype=complex)
    s[0] = 1
    check(abs(wnorm(fourier(4) @ s, (4,), 3) - 1) < 1e-12, "stabilizer equality")
    # Theorem 4(3): the step of the proof, |N(phi_n) - delta| <= sqrt(1-delta^2) N(psi_n) + delta ||perp_n - e_0||,
    # for the T-state family (n = 9), and a large gap at delta = 1 for a random 9-qubit psi (alpha = 2)
    n = 9
    T = np.array([1, np.exp(1j * np.pi / 4)]) / math.sqrt(2)
    e0 = np.zeros(2 ** n, dtype=complex)
    e0[0] = 1
    for psi in (np.array([1.0 + 0j]), None):
        if psi is not None and psi.size == 1:
            psi = T
            for _ in range(n - 1):
                psi = np.kron(psi, T)
        else:
            psi = rand_state(2 ** n)
        perp = e0 - np.vdot(psi, e0) * psi
        perp /= np.linalg.norm(perp)
        for delta in (0.3, 0.6, 1.0):
            phi = math.sqrt(1 - delta ** 2) * psi + delta * perp
            check(abs(abs(np.vdot(psi, phi)) - math.sqrt(1 - delta ** 2)) < 1e-12, "distance delta")
            Nphi, Npsi = P(phi, (2,) * n, 2) ** 0.125, P(psi, (2,) * n, 2) ** 0.125
            check(abs(Nphi - delta) <= math.sqrt(1 - delta ** 2) * Npsi + delta * np.linalg.norm(perp - e0) + TOL, "proof step of Theorem 4(3)")
            check(Nphi - Npsi <= delta + TOL, "1-Lipschitz on the family")
    gap = Nphi - Npsi  # random psi, delta = 1
    check(gap > 0.4, f"gap at delta = 1: {gap}")
    return gap


def theorem5_tests():
    # (2) L^2 slice inequality with the literal cube average, split and non-split subgroups
    cases = [((4, 2), lambda g: g[1], 2), ((8,), lambda g: g[0] % 2, 2), ((2, 4), lambda g: g[0], 2), ((6,), lambda g: g[0] % 3, 3)]
    for dims, coset_of, r in cases:
        elems, add = group(dims)
        G = len(elems)
        cosets = {}
        for e in elems:
            cosets.setdefault(coset_of(e), []).append(e)
        # subgroup H = coset of 0, as a group of its own with induced addition
        H = cosets[coset_of(elems[0])]
        for trial in range(3):
            f = RNG.standard_normal(G) + 1j * RNG.standard_normal(G)
            if trial == 2:  # single-coset function: equality
                f = np.array([f[i] if coset_of(e) == coset_of(elems[1]) else 0 for i, e in enumerate(elems)])
            lhs = u3_brute(f, elems, add) ** 2
            rhs = 0.0
            for key, cl in cosets.items():
                s = cl[0]
                fc = [f[elems.index(add(s, h))] for h in H]
                rhs += u3_brute(np.array(fc), H, add) ** 2
            rhs /= len(cosets)
            check(lhs <= rhs * (1 + TOL) + 1e-15, f"L2 slice {dims}")
            if trial == 2:
                check(abs(lhs - rhs) < 1e-9 * max(rhs, 1e-12), "single-coset equality")
    # (1) coset-wise Clifford transform on G = Z_2 x Z_4 (H = {0} x Z_4), and on Z_8 with H = 2Z_8 (non-split)
    for _ in range(4):
        f = rand_state(8)
        Us = [random_clifford([4]) for _ in range(2)]
        Vf = np.concatenate([Us[0] @ f[:4], Us[1] @ f[4:]])
        a, b = P(f, (2, 4), 2), P(Vf, (2, 4), 2)
        check(b <= 8 * a * (1 + TOL) and a <= 8 * b * (1 + TOL), "Theorem 5(1) split")
        g = np.zeros(8, dtype=complex)
        g[0::2] = Us[0] @ f[0::2]
        g[1::2] = Us[1] @ f[1::2]
        a, b = P(f, (8,), 2), P(g, (8,), 2)
        check(b <= 8 * a * (1 + TOL) and a <= 8 * b * (1 + TOL), "Theorem 5(1) non-split")


# ---------------------------------------------------------------- 4. mutations
def mutations():
    rejected = 0

    def expect_fail(fn, name):
        nonlocal rejected
        try:
            fn()
        except AssertionError:
            rejected += 1
        else:
            raise RuntimeError(f"false variant not rejected: {name}")

    def m1():  # capacity exponent 2 alpha - 2
        assert 1.0 <= 2 ** 2 * controlled_hadamard_P(6, 2)

    def m2():  # Lipschitz constant 0.4
        g = theorem4_gap
        assert g <= 0.4  # Lipschitz constant 0.4 at delta = 1

    def m3():  # CCZ_p formula with 3p instead of 3(p - 1), p = 3
        d = 3
        w = np.exp(2j * np.pi / d)
        psi = np.array([w ** (x * y * z) for x in range(d) for y in range(d) for z in range(d)]) / d ** 1.5
        wrong = 1 / 27 + 3 * 3 / 81 + 8 / 729
        assert abs(P(psi, (3, 3, 3), 2) - wrong) < 1e-9

    def m4():  # Lemma 3 without the CRT condition: A_j - A_k singular mod 4 (A_0 = 0, A_1 = 2)
        # stabilizer groups {W_{a, A a}} intersect in W_{2, 0}: assert (wrongly) trivial intersection
        inter = [a for a in range(4) if (0 * a) % 4 == (2 * a) % 4 and a != 0]
        assert not inter

    def m5():  # L^2 slice with an extra factor r^{-1/2} on the right (constant function on Z_8, H = 2Z_8)
        elems, add = group((8,))
        f = np.ones(8)
        lhs = u3_brute(f, elems, add) ** 2
        assert lhs <= 2 ** -0.5 * 1.0

    def m6():  # "integer orders only" dropped: claim the bound also at alpha = 3/2 for B = B_fail
        A_ratio_ok = 2 ** -3 * lemma4_A[1] ** B_fail <= 2 ** 2 * lemma4_A[0] ** B_fail
        assert A_ratio_ok

    def m7():  # M_1 bounded by 3 bits for controlled-H (false: grows like m/2)
        dim = 2 ** 8
        s0 = np.zeros(dim, dtype=complex)
        s0[0] = 1
        s1 = np.full(dim, 2 ** (-4), dtype=complex)
        psi = np.concatenate([s0, s1]) / math.sqrt(2)
        e2 = weyl_abs(psi, (2,) * 9) ** 2
        with np.errstate(divide="ignore", invalid="ignore"):
            M1 = -np.sum(np.where(e2 > 0, e2 * np.log2(e2), 0.0)) / 2 ** 9
        assert M1 <= 3

    def m8():  # Theorem 1 with exponent alpha instead of 2 alpha (weaker weights) on K = <Z_4^2>
        projs, _ = projectors_from_group([clock(4) @ clock(4)], 4)
        worst = 0.0
        for _ in range(40):
            psi = rand_state(4)
            rhs = 0.0
            for Pi in projs:
                c = Pi @ psi
                p = float(np.vdot(c, c).real)
                rhs += p * P(c / math.sqrt(p), (4,), 2) ** (1 / 2)
            worst = max(worst, P(psi, (4,), 2) / rhs ** 2)
        assert worst <= 0.5  # false: the ratio exceeds 1/2

    for fn in (m1, m2, m3, m4, m5, m6, m7, m8):
        expect_fail(fn, fn.__name__)
    return rejected


def refusals():
    here = os.path.dirname(os.path.abspath(__file__))
    scripts = ["micro_test.py", "verifier_exact.py", "verify_cleanroom.py", "stress.py"]
    for s in scripts:
        res = subprocess.run([sys.executable, "-O", os.path.join(here, s)], capture_output=True, text=True)
        check(res.returncode != 0 and "Verification requires assertions" in res.stderr, f"-O refusal of {s}")
    return len(scripts)


if __name__ == "__main__":
    recompute()
    theorem1_tests()
    theorem2_tests()
    B_fail = attainment_and_excluded()
    theorem4_gap = theorem4_tests()
    theorem5_tests()
    # data for m6
    eps, L = 0.25, 4
    phi = np.zeros(16, dtype=complex)
    phi[0] = phi[15] = 1
    for j in range(L):
        phi[2 ** j] = math.sqrt(eps)
    phi /= np.linalg.norm(phi)
    lemma4_A = (P(phi, (2,) * 4, 1.5), P(phi, (2,) * 4, 1.5) + eps ** 3 * 64 / (16 * 3 ** 3))
    n_mut = mutations()
    n_ref = refusals()
    print(f"stress checks done: {CHECKS} checks passed, {n_mut} false variants rejected, {n_ref}/{n_ref} -O refusals verified")
