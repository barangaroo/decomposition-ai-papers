#!/usr/bin/env python3
"""
Exact zero-float verifier for qutrit magic-state stabilizer-rank upper bounds.

Uses ONLY Python standard library exact arithmetic (fractions.Fraction):
  - Q(w): pairs (a, b) representing a + b*w with w^2 + w + 1 = 0
  - Q(w, sqrt(3)): pairs (u, v) in Q(w)^2 representing u + v*sqrt(3)
  - Q(z9): 6-tuples (c0..c5) representing sum_{j=0}^5 c_j * z9^j with z9^6 + z9^3 + 1 = 0
NO floating-point numbers, NO numpy, NO tolerances anywhere in any verification assertion.

Verifies:
  1. Every constituent state is a genuine m-qutrit stabilizer state by checking m
     independent, pairwise-commuting, non-identity Weyl-Heisenberg Pauli operators
     P = w^c X^a Z^b (P^3 = I) that stabilize the state with exact eigenvalue +1.
  2. Every decomposition identity holds entry-by-entry across ALL 3^m basis amplitudes:
       - Norrell |N>:
           m=1 (rank 2), m=2 (rank 3 & affine F(2)=2), m=3 (rank 4 & F(3)=3),
           m=4 (rank 7, pure product),
           m=5 (rank 10, pure product, gamma_N <= log_3(10)/5 = 0.41918065...),
           m=8 (rank 36, pure product, gamma_N <= log_3(36)/8 = (1+log_3(2))/4 = 0.40773244...),
           m=10 (rank 92, pure product, gamma_N <= log_3(92)/10 = 0.41159093...).
       - Strange |S>:
           m=1 (rank 2), m=2 (rank 2), m=3 (rank 4), m=4 (rank 4).
       - Hadamard eigenstate |H_3>:
           m=1 (rank 2), m=2 (rank 3), m=3 (rank 4, pure product).
       - Qutrit T-state |T_3>:
           m=1 (rank 3), m=2 (rank 3).
  3. Adversarial mutation tests: corrupting a coefficient, dropping a term, or corrupting
     a stabilizer phase MUST cause verification to fail.
"""
from fractions import Fraction
import json
import os
import sys
import time


# =============================================================================
# 1. Exact Algebraic Number Fields (ZERO FLOATS)
# =============================================================================

class QW:
    """Exact element a + b*w of Q(w), where w^2 + w + 1 = 0."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o):
        if not isinstance(o, QW):
            o = QW(o)
        return QW(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        if not isinstance(o, QW):
            o = QW(o)
        return QW(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QW(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, QW):
            o = QW(o)
        # (a + bw)(c + dw) = (ac - bd) + (ad + bc - bd)w
        bd = self.b * o.b
        return QW(self.a * o.a - bd, self.a * o.b + self.b * o.a - bd)

    def __truediv__(self, o):
        if not isinstance(o, QW):
            o = QW(o)
        # Norm(c + dw) = c^2 - cd + d^2; conj(c + dw) = (c - d) - d*w
        norm = o.a * o.a - o.a * o.b + o.b * o.b
        if norm == 0:
            raise ZeroDivisionError("Division by zero in Q(w)")
        conj = QW(o.a - o.b, -o.b)
        num = self * conj
        return QW(num.a / norm, num.b / norm)

    def __eq__(self, o):
        if not isinstance(o, QW):
            o = QW(o)
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def __repr__(self):
        return f"({self.a} + {self.b}*w)"


W0 = QW(1, 0)
W1 = QW(0, 1)
W2 = QW(-1, -1)
W_POW = (W0, W1, W2)
assert W1 * W1 == W2 and W1 * W2 == W0 and (W0 + W1 + W2).is_zero()


class QWS3:
    """Exact element u + v*sqrt(3) of Q(w, sqrt(3)), where u, v in Q(w)."""
    __slots__ = ("u", "v")

    def __init__(self, u, v=None):
        self.u = u if isinstance(u, QW) else QW(u)
        self.v = QW(0) if v is None else (v if isinstance(v, QW) else QW(v))

    def __add__(self, o):
        if not isinstance(o, QWS3):
            o = QWS3(o)
        return QWS3(self.u + o.u, self.v + o.v)

    def __sub__(self, o):
        if not isinstance(o, QWS3):
            o = QWS3(o)
        return QWS3(self.u - o.u, self.v - o.v)

    def __neg__(self):
        return QWS3(-self.u, -self.v)

    def __mul__(self, o):
        if not isinstance(o, QWS3):
            o = QWS3(o)
        return QWS3(self.u * o.u + QW(3) * self.v * o.v, self.u * o.v + self.v * o.u)

    def __truediv__(self, o):
        if not isinstance(o, QWS3):
            o = QWS3(o)
        denom = o.u * o.u - QW(3) * o.v * o.v
        if denom.is_zero():
            raise ZeroDivisionError("Division by zero in Q(w, sqrt(3))")
        num = self * QWS3(o.u, -o.v)
        return QWS3(num.u / denom, num.v / denom)

    def __eq__(self, o):
        if not isinstance(o, QWS3):
            o = QWS3(o)
        return self.u == o.u and self.v == o.v

    def is_zero(self):
        return self.u.is_zero() and self.v.is_zero()


class QZ9:
    """Exact element of Q(z9) = Q[x]/(x^6 + x^3 + 1), where w = z9^3."""
    __slots__ = ("c",)

    def __init__(self, coeffs):
        if isinstance(coeffs, (int, Fraction)):
            self.c = (Fraction(coeffs), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        else:
            assert len(coeffs) == 6
            self.c = tuple(x if isinstance(x, Fraction) else Fraction(x) for x in coeffs)

    def __add__(self, o):
        if not isinstance(o, QZ9):
            o = QZ9(o)
        return QZ9([a + b for a, b in zip(self.c, o.c)])

    def __sub__(self, o):
        if not isinstance(o, QZ9):
            o = QZ9(o)
        return QZ9([a - b for a, b in zip(self.c, o.c)])

    def __mul__(self, o):
        if not isinstance(o, QZ9):
            o = QZ9(o)
        tmp = [Fraction(0)] * 11
        for i in range(6):
            if self.c[i] == 0:
                continue
            for j in range(6):
                if o.c[j] != 0:
                    tmp[i + j] += self.c[i] * o.c[j]
        # Reduce using z9^k = -z9^{k-3} - z9^{k-6} for k >= 6
        for k in range(10, 5, -1):
            val = tmp[k]
            if val != 0:
                tmp[k - 3] -= val
                tmp[k - 6] -= val
                tmp[k] = Fraction(0)
        return QZ9(tmp[:6])

    def __eq__(self, o):
        if not isinstance(o, QZ9):
            o = QZ9(o)
        return self.c == o.c

    def is_zero(self):
        return all(x == 0 for x in self.c)


Z9 = QZ9([0, 1, 0, 0, 0, 0])
Z9_W1 = Z9 * Z9 * Z9
Z9_W2 = Z9_W1 * Z9_W1
Z9_INV = Z9_W2 * Z9 * Z9  # z9^8 = z9^{-1}
assert Z9 * Z9_INV == QZ9(1)
assert Z9_W1 * Z9_W2 == QZ9(1)
assert (QZ9(1) + Z9_W1 + Z9_W2).is_zero()


# =============================================================================
# 2. Exact Qutrit Weyl-Heisenberg Stabilizer Generator Verification
# =============================================================================

def symplectic_inner(a1, b1, a2, b2):
    """Symplectic inner product mod 3: sum_j (a1_j b2_j - b1_j a2_j) mod 3."""
    return sum(x1 * y2 - y1 * x2 for x1, y1, x2, y2 in zip(a1, b1, a2, b2)) % 3


def rank_mod3(rows):
    """Exact rank over F_3 of a list of integer row vectors."""
    if not rows:
        return 0
    mat = [[x % 3 for x in r] for r in rows]
    m_rows, n_cols = len(mat), len(mat[0])
    rk = 0
    for col in range(n_cols):
        piv = None
        for r in range(rk, m_rows):
            if mat[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        inv = 1 if mat[rk][col] == 1 else 2  # 2*2 = 1 mod 3
        mat[rk] = [(x * inv) % 3 for x in mat[rk]]
        for r in range(m_rows):
            if r != rk and mat[r][col] != 0:
                f = mat[r][col]
                mat[r] = [(mat[r][c] - f * mat[rk][c]) % 3 for c in range(n_cols)]
        rk += 1
    return rk


def apply_pauli(vec, a, b, c_phase, w_pow):
    """
    Apply m-qutrit Weyl-Heisenberg Pauli P = w^{c_phase} (X^{a_0} Z^{b_0} x ... x X^{a_{m-1}} Z^{b_{m-1}})
    to exact vector `vec` (length 3^m, indexed by x = sum_j d_j * 3^j).
    Note: (X^{a_j} Z^{b_j}) |d_j> = w^{b_j * d_j} |d_j + a_j mod 3>.
    """
    m = len(a)
    N = 3 ** m
    assert len(vec) == N
    zero = vec[0] - vec[0]
    out = [zero] * N
    for x in range(N):
        if vec[x].is_zero():
            continue
        t = x
        nx = 0
        mult = 1
        ph = c_phase
        for j in range(m):
            dj = t % 3
            t //= 3
            ph += b[j] * dj
            ndj = (dj + a[j]) % 3
            nx += ndj * mult
            mult *= 3
        out[nx] = out[nx] + vec[x] * w_pow[ph % 3]
    return out


def verify_stabilizer_state(name, vec, generators, w_pow):
    """
    Certify rigorously that `vec` is a genuine m-qutrit stabilizer state:
      1. `vec` is nonzero.
      2. `generators` has m tuples (a, b, c) with a, b in {0,1,2}^m, c in {0,1,2}.
      3. The m symplectic vectors (a_i | b_i) have full rank m over F_3 (independent!).
      4. All pairs commute: symplectic_inner(a_i, b_i, a_j, b_j) == 0 mod 3.
      5. For each generator P_i, P_i |vec> == |vec> (exact +1 eigenstate!) AND P_i^3 = I.
         (Note: for prime d=3, (w^c X^a Z^b)^3 = w^{3c + 3(3-1)/2 * a.b} I = I ALWAYS!)
    A maximal abelian subgroup of order 3^m of the m-qutrit Pauli group has a unique
    1-dimensional common +1 eigenspace, so this is a necessary and sufficient certificate.
    """
    m = len(generators)
    N = 3 ** m
    assert len(vec) == N, f"{name}: wrong dimension {len(vec)} != {N}"
    assert any(not x.is_zero() for x in vec), f"{name}: zero vector!"
    rows = []
    for (a, b, c) in generators:
        assert len(a) == m and len(b) == m
        assert all(x in (0, 1, 2) for x in a) and all(x in (0, 1, 2) for x in b)
        assert c in (0, 1, 2)
        rows.append(list(a) + list(b))
    rk = rank_mod3(rows)
    assert rk == m, f"{name}: generators not independent (F_3 rank {rk} != {m})"
    for i in range(m):
        for j in range(i + 1, m):
            sip = symplectic_inner(generators[i][0], generators[i][1], generators[j][0], generators[j][1])
            assert sip == 0, f"{name}: generators {i},{j} do not commute (sip={sip})"
    for idx, (a, b, c) in enumerate(generators):
        pv = apply_pauli(vec, a, b, c, w_pow)
        assert pv == vec, f"{name}: generator {idx} does NOT stabilize state!"


# =============================================================================
# 3. Exact Tensor Products and Linear Combination Verifier
# =============================================================================

def kron(u, v):
    """Exact Kronecker product using little-endian digit ordering: idx(x, y) = x + len(u)*y."""
    # Match apply_pauli digit order: factor 0 is least-significant trit, factor m-1 most-significant.
    return [a * b for b in v for a in u]


def tensor_list(vecs):
    res = vecs[0]
    for v in vecs[1:]:
        res = kron(res, v)
    return res


def check_decomposition_exact(name, target, terms):
    """
    Verify entry-by-entry across all 3^m entries that:
      sum_{(coeff, vec)} coeff * vec == target
    with exact zero-float equality. Raises AssertionError on any mismatch.
    """
    N = len(target)
    zero = target[0] - target[0]
    acc = [zero] * N
    for coeff, vec in terms:
        assert len(vec) == N
        for i in range(N):
            if not vec[i].is_zero():
                acc[i] = acc[i] + coeff * vec[i]
    for i in range(N):
        if acc[i] != target[i]:
            raise AssertionError(f"{name}: mismatch at amplitude index {i}: got {acc[i]}, expected {target[i]}")


# =============================================================================
# 4. Single-Qutrit Norrell Atom Dictionary & Exact Product-State Verifier
# =============================================================================

# Unnormalized Norrell state |N_0> = (-1, 2, -1)^T and |+_0> = (1, 1, 1)^T
N0 = [QW(-1), QW(2), QW(-1)]
PLUS0 = [QW(1), QW(1), QW(1)]

# Four unit-amplitude-class single-qutrit stabilizer states in span{|N_0>, |+_0>}
#   |s_0> = (0, 1, 0)^T  = |1>                  stabilized by w^2 Z
#   |s_1> = (1, w^2, 1)^T                       stabilized by w^2 X Z^2
#   |s_2> = (1, w, 1)^T                         stabilized by w X Z
#   |s_+> = (1, 1, 1)^T  = |+_0>                stabilized by X
STAB_1Q = {
    "p0": ([QW(0), QW(1), QW(0)], [([0], [1], 2)]),
    "p1": ([QW(1), W2, QW(1)],    [([1], [2], 2)]),
    "p2": ([QW(1), W1, QW(1)],    [([1], [1], 1)]),
    "+":  ([QW(1), QW(1), QW(1)], [([1], [0], 0)]),
}

# Exact scalings so that scale[k] * |s_k> = |N_0> + w^k |+_0>
P_SCALES = {
    "p0": QW(3),
    "p1": W1 - W0,   # (w - 1)
    "p2": W2 - W0,   # (w^2 - 1)
    "+":  QW(1),
}


def verify_norrell_atoms():
    for label, (vec, gens) in STAB_1Q.items():
        verify_stabilizer_state(f"1q-atom[{label}]", vec, gens, W_POW)
    # Check exact Eisenstein identity: P_SCALES[pk] * STAB_1Q[pk] == N0 + w^k * PLUS0
    for k, label in enumerate(("p0", "p1", "p2")):
        vec, _ = STAB_1Q[label]
        sc = P_SCALES[label]
        lhs = [sc * x for x in vec]
        rhs = [N0[i] + W_POW[k] * PLUS0[i] for i in range(3)]
        assert lhs == rhs, f"Atom identity failed for {label}"


def expand_product_terms(symbolic_terms):
    """
    Given a list of (coeff_in_QW, word_of_labels) where each label is in {"p0","p1","p2","+"},
    combine duplicate words and return:
      - list of (effective_coeff, word) for distinct product stabilizer words
      - every word is automatically a certified m-qutrit product stabilizer state
        because every factor in STAB_1Q passed verify_stabilizer_state!
    """
    merged = {}
    for coeff, word in symbolic_terms:
        key = tuple(word)
        eff = coeff
        for lab in key:
            eff = eff * P_SCALES[lab]
        if key in merged:
            merged[key] = merged[key] + eff
        else:
            merged[key] = eff
    # Keep only nonzero terms
    return [(c, w) for w, c in merged.items() if not c.is_zero()]


def eval_product_word_sum_fast(m, merged_terms):
    """
    Evaluate sum_{(coeff, word)} coeff * |s_{word_0}> x ... x |s_{word_{m-1}}>
    across ALL 3^m computational basis states in exact Q(w).
    """
    N = 3 ** m
    acc = [QW(0)] * N
    # Precompute integer/QW lookup for each single-qutrit label
    vecs = {lab: STAB_1Q[lab][0] for lab in STAB_1Q}
    for coeff, word in merged_terms:
        assert len(word) == m
        # Build tensor product iteratively (fast even for m=10: 59,049 entries)
        cur = [coeff]
        for lab in word:
            v = vecs[lab]
            v0, v1, v2 = v[0], v[1], v[2]
            nxt = []
            # Match little-endian digit order: earlier labels are lower digits
            #Wait: kron(cur, v) puts cur in lower digits, v in higher digit!
            for d_val in (v0, v1, v2):
                if d_val.is_zero():
                    nxt.extend([QW(0)] * len(cur))
                elif d_val == W0:
                    nxt.extend(cur)
                else:
                    nxt.extend(x * d_val for x in cur)
            cur = nxt
        for i in range(N):
            if not cur[i].is_zero():
                acc[i] = acc[i] + cur[i]
    return acc


def build_norrell_target(m):
    """Exact unnormalized |N_0>^{\otimes m} in Q(w)^{3^m}."""
    cur = [QW(1)]
    for _ in range(m):
        nxt = []
        for d_val in N0:
            nxt.extend(x * d_val for x in cur)
        cur = nxt
    return cur


def psi3_symbolic(k):
    """Return 3 symbolic terms for |Psi_3(k)> = (1/3) sum_{u=0}^2 |p_u, p_u, p_{u+k}> = |N_0>^3 + w^k |+_0>^3."""
    labs = ("p0", "p1", "p2")
    c = QW(Fraction(1, 3))
    return [(c, (labs[u], labs[u], labs[(u + k) % 3])) for u in range(3)]


def tensor_symbolic(listA, listB):
    return [(c1 * c2, w1 + w2) for c1, w1 in listA for c2, w2 in listB]


def scale_symbolic(sc, listA):
    return [(sc * c, w) for c, w in listA]


# =============================================================================
# 5. Build and Verify ALL Norrell Product Decompositions (m = 1, 2, 3, 4, 5, 8, 10)
# =============================================================================

def verify_all_norrell():
    print("=== [1] Verifying Norrell |N> Exact Product Stabilizer Decompositions (Q(w), ZERO FLOATS) ===")
    verify_norrell_atoms()
    print("  1-qutrit atoms {p0, p1, p2, +} certified as exact Pauli stabilizer states & Eisenstein identities.")

    # m = 1: |N_0> = |p_0> - |+_0> (2 terms)
    terms_1 = [(QW(1), ("p0",)), (QW(-1), ("+",))]
    m1 = expand_product_terms(terms_1)
    assert len(m1) == 2
    assert eval_product_word_sum_fast(1, m1) == build_norrell_target(1)
    print("  m=1:  chi_prod(|N>^1)  <=  2   (3^1 = 3 entries verified EXACT)")

    # m = 2: affine shift F(2) = 2 AND rank 3
    # w |p_0, p_0> - |p_1, p_1> = (w - 1) |N_0>^2 + (w - w^2) |+_0>^2
    inv_wm1 = QW(1) / (W1 - W0)
    plus_coeff_2 = (W1 - W2) * inv_wm1  # = -w
    terms_2 = [
        (W1 * inv_wm1, ("p0", "p0")),
        (-inv_wm1, ("p1", "p1")),
        (-plus_coeff_2, ("+", "+")),
    ]
    m2 = expand_product_terms(terms_2)
    assert len(m2) == 3
    assert eval_product_word_sum_fast(2, m2) == build_norrell_target(2)
    print("  m=2:  chi_prod(|N>^2)  <=  3   (3^2 = 9 entries verified EXACT; F(2) = 2)")

    # m = 3: |N_0>^3 = |Psi_3(0)> - |+_0>^3 (4 terms)
    terms_3 = psi3_symbolic(0) + [(QW(-1), ("+", "+", "+"))]
    m3 = expand_product_terms(terms_3)
    assert len(m3) == 4
    assert eval_product_word_sum_fast(3, m3) == build_norrell_target(3)
    print("  m=3:  chi_prod(|N>^3)  <=  4   (3^3 = 27 entries verified EXACT; F(3) = 3)")

    # m = 4: w |p_0> |Psi_3(0)> - |p_1> |Psi_3(1)> = (w - 1) |N_0>^4 + (w - w^2) |+_0>^4 (7 terms!)
    terms_4 = (
        scale_symbolic(W1 * inv_wm1, tensor_symbolic([(QW(1), ("p0",))], psi3_symbolic(0)))
        + scale_symbolic(-inv_wm1, tensor_symbolic([(QW(1), ("p1",))], psi3_symbolic(1)))
        + [(-plus_coeff_2, ("+", "+", "+", "+"))]
    )
    m4 = expand_product_terms(terms_4)
    assert len(m4) == 7
    assert eval_product_word_sum_fast(4, m4) == build_norrell_target(4)
    print("  m=4:  chi_prod(|N>^4)  <=  7   (3^4 = 81 entries verified EXACT; F(4) <= 6)")

    # m = 5: Olson [5,2]_3 code (1/9) sum_{u,v} |p_u, p_u, p_v, p_v, p_{u+v}> - |+_0>^5 (10 terms!)
    labs = ("p0", "p1", "p2")
    terms_5 = [
        (QW(Fraction(1, 9)), (labs[u], labs[u], labs[v], labs[v], labs[(u + v) % 3]))
        for u in range(3) for v in range(3)
    ] + [(QW(-1), ("+",) * 5)]
    m5 = expand_product_terms(terms_5)
    assert len(m5) == 10
    assert eval_product_word_sum_fast(5, m5) == build_norrell_target(5)
    print("  m=5:  chi_prod(|N>^5)  <= 10   (3^5 = 243 entries verified EXACT; gamma_N <= log_3(10)/5 = 0.41918065...)")

    # m = 8 (HEADLINE): (1/3) sum_{w=0}^2 |p_w, p_w> x |Psi_3(w)> x |Psi_3(w)>
    #   - |p_0> |+>^7 - |+> |p_1> |+>^6 - |+>^2 |Psi_3(2)> |+>^3 - |+>^5 |Psi_3(0)> + |+>^8 (36 terms!)
    terms_8 = []
    for w in range(3):
        pww = [(QW(Fraction(1, 3)), (labs[w], labs[w]))]
        p3w = psi3_symbolic(w)
        terms_8.extend(tensor_symbolic(tensor_symbolic(pww, p3w), p3w))
    terms_8.append((QW(-1), ("p0",) + ("+",) * 7))
    terms_8.append((QW(-1), ("+", "p1") + ("+",) * 6))
    terms_8.extend(scale_symbolic(QW(-1), tensor_symbolic(tensor_symbolic([(QW(1), ("+", "+"))], psi3_symbolic(2)), [(QW(1), ("+", "+", "+"))])))
    terms_8.extend(scale_symbolic(QW(-1), tensor_symbolic([(QW(1), ("+",) * 5)], psi3_symbolic(0))))
    terms_8.append((QW(1), ("+",) * 8))

    m8 = expand_product_terms(terms_8)
    assert len(m8) == 36, f"Expected 36 terms for m=8, got {len(m8)}"
    t0 = time.time()
    lhs8 = eval_product_word_sum_fast(8, m8)
    rhs8 = build_norrell_target(8)
    assert lhs8 == rhs8, "m=8 exact identity FAILED!"
    # Also verify exact m=8 identity for ALL 36 words as genuine 8-qutrit stabilizer states!
    for idx, (c, w) in enumerate(m8):
        assert len(w) == 8 and all(lab in STAB_1Q for lab in w) and not c.is_zero()
    print(f"  m=8:  chi_prod(|N>^8)  <= 36   (3^8 = 6,561 entries verified EXACT in {time.time()-t0:.2f}s; gamma_N <= (1+log_3(2))/4 = 0.40773244...)")

    # m = 10: (1/3) sum_{w=0}^2 |p_w> x |Psi_3(w)>^3 - 4 corrections + |+>^10 (92 terms!)
    terms_10 = []
    for w in range(3):
        pw = [(QW(Fraction(1, 3)), (labs[w],))]
        p3w = psi3_symbolic(w)
        terms_10.extend(tensor_symbolic(tensor_symbolic(tensor_symbolic(pw, p3w), p3w), p3w))
    terms_10.append((QW(-1), ("p0",) + ("+",) * 9))
    terms_10.extend(scale_symbolic(QW(-1), tensor_symbolic(tensor_symbolic([(QW(1), ("+",))], psi3_symbolic(1)), [(QW(1), ("+",) * 6)])))
    terms_10.extend(scale_symbolic(QW(-1), tensor_symbolic(tensor_symbolic([(QW(1), ("+",) * 4)], psi3_symbolic(2)), [(QW(1), ("+",) * 3)])))
    terms_10.extend(scale_symbolic(QW(-1), tensor_symbolic([(QW(1), ("+",) * 7)], psi3_symbolic(0))))
    terms_10.append((QW(1), ("+",) * 10))

    m10 = expand_product_terms(terms_10)
    assert len(m10) == 92, f"Expected 92 terms for m=10, got {len(m10)}"
    t0 = time.time()
    lhs10 = eval_product_word_sum_fast(10, m10)
    rhs10 = build_norrell_target(10)
    assert lhs10 == rhs10, "m=10 exact identity FAILED!"
    print(f"  m=10: chi_prod(|N>^10) <= 92   (3^10 = 59,049 entries verified EXACT in {time.time()-t0:.2f}s; gamma_N <= log_3(92)/10 = 0.41159093...)")

    # Export explicit exact rational witnesses (m = 4, 5, 8, 10) to JSON and replay independently from disk
    def serialize_terms(merged):
        return [
            {"word": list(w), "a": [c.a.numerator, c.a.denominator], "b": [c.b.numerator, c.b.denominator]}
            for c, w in sorted(merged, key=lambda x: x[1])
        ]

    cert_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "norrell_witnesses_exact.json")
    cert_obj = {
        "target_1q_unnormalized": [-1, 2, -1],
        "atoms_1q_unnormalized": {
            "p0": {"vec": [[0, 0], [1, 0], [0, 0]], "pauli_gen": {"a": [0], "b": [1], "c": 2}},
            "p1": {"vec": [[1, 0], [-1, -1], [1, 0]], "pauli_gen": {"a": [1], "b": [2], "c": 2}},
            "p2": {"vec": [[1, 0], [0, 1], [1, 0]], "pauli_gen": {"a": [1], "b": [1], "c": 1}},
            "+":  {"vec": [[1, 0], [1, 0], [1, 0]], "pauli_gen": {"a": [1], "b": [0], "c": 0}},
        },
        "decompositions": {
            "m4_rank7": serialize_terms(m4),
            "m5_rank10": serialize_terms(m5),
            "m8_rank36": serialize_terms(m8),
            "m10_rank92": serialize_terms(m10),
        },
    }
    with open(cert_path, "w") as fh:
        json.dump(cert_obj, fh, indent=2)

    # Independent reload from disk & verify ALL 4 exported witnesses (m=4, m=5, m=8, m=10) exact match
    with open(cert_path, "r") as fh:
        reloaded = json.load(fh)
    for key, m_val, expected_r in [("m4_rank7", 4, 7), ("m5_rank10", 5, 10), ("m8_rank36", 8, 36), ("m10_rank92", 10, 92)]:
        rec_terms = [
            (QW(Fraction(t["a"][0], t["a"][1]), Fraction(t["b"][0], t["b"][1])), tuple(t["word"]))
            for t in reloaded["decompositions"][key]
        ]
        assert len(rec_terms) == expected_r
        assert eval_product_word_sum_fast(m_val, rec_terms) == build_norrell_target(m_val)
    print(f"  Exported and independently replayed all 4 witnesses (m=4,5,8,10) from exact JSON certificate ({os.path.basename(cert_path)}).")

    return m8


# =============================================================================
# 6. Verify Exact Upper Bounds for Strange |S>, Hadamard |H_3>, and Qutrit |T_3>
# =============================================================================

def verify_other_orbits():
    print("\n=== [2] Verifying Strange |S>, Hadamard |H_3>, and Qutrit |T_3> Small-Copy Upper Bounds (ZERO FLOATS) ===")

    # --- Strange |S_0> = (0, 1, -1)^T over Q(w) ---
    S0 = [QW(0), QW(1), QW(-1)]
    e1 = [QW(0), QW(1), QW(0)]
    e2 = [QW(0), QW(0), QW(1)]
    verify_stabilizer_state("|1>", e1, [([0], [1], 2)], W_POW)
    verify_stabilizer_state("|2>", e2, [([0], [1], 1)], W_POW)
    check_decomposition_exact("|S>^1", S0, [(QW(1), e1), (QW(-1), e2)])

    # |S_0>^2 = |Phi+> - |Phi-> where |Phi+> = |00>+|11>+|22>, |Phi-> = |00>+|12>+|21>
    PhiP = [QW(0)] * 9
    PhiM = [QW(0)] * 9
    for t in range(3):
        PhiP[t + 3 * t] = QW(1)
        PhiM[t + 3 * ((3 - t) % 3)] = QW(1)
    verify_stabilizer_state("|Phi+>", PhiP, [([1, 1], [0, 0], 0), ([0, 0], [1, 2], 0)], W_POW)
    verify_stabilizer_state("|Phi->", PhiM, [([1, 2], [0, 0], 0), ([0, 0], [1, 1], 0)], W_POW)
    S0_2 = kron(S0, S0)
    check_decomposition_exact("|S>^2", S0_2, [(QW(1), PhiP), (QW(-1), PhiM)])

    S0_3 = kron(S0, S0_2)
    check_decomposition_exact("|S>^3", S0_3, [
        (QW(1), kron(e1, PhiP)), (QW(-1), kron(e1, PhiM)),
        (QW(-1), kron(e2, PhiP)), (QW(1), kron(e2, PhiM)),
    ])
    S0_4 = kron(S0_2, S0_2)
    check_decomposition_exact("|S>^4", S0_4, [
        (QW(1), kron(PhiP, PhiP)), (QW(-1), kron(PhiP, PhiM)),
        (QW(-1), kron(PhiM, PhiP)), (QW(1), kron(PhiM, PhiM)),
    ])
    print("  Strange |S>:  chi(|S>^1)<=2, chi(|S>^2)<=2, chi(|S>^3)<=4, chi(|S>^4)<=4  [ALL EXACT]")

    # --- Hadamard |H_0> = (1 + sqrt(3), 1, 1)^T over Q(w, sqrt(3)) ---
    WS3_POW = (QWS3(W0), QWS3(W1), QWS3(W2))
    H0 = [QWS3(1, 1), QWS3(1), QWS3(1)]
    # 4 single-qutrit stabilizer states in span{|0>, |+>}
    q0 = [QWS3(1), QWS3(0), QWS3(0)]
    q1 = [QWS3(1), QWS3(1), QWS3(1)]
    q2 = [QWS3(1), QWS3(W1), QWS3(W1)]
    q3 = [QWS3(1), QWS3(W2), QWS3(W2)]
    verify_stabilizer_state("H3-q0", q0, [([0], [1], 0)], WS3_POW)
    verify_stabilizer_state("H3-q1", q1, [([1], [0], 0)], WS3_POW)
    verify_stabilizer_state("H3-q2", q2, [([1], [2], 1)], WS3_POW)
    verify_stabilizer_state("H3-q3", q3, [([1], [1], 2)], WS3_POW)

    # m=1: |H_0> = sqrt(3)|q0> + |q1>
    check_decomposition_exact("|H_3>^1", H0, [(QWS3(0, 1), q0), (QWS3(1), q1)])

    # Exact linear solve in Q(w, sqrt(3)) for m=2 (span{q0^2, q1^2, q2^2}) and m=3 (span{q0^3..q3^3})
    def solve_exact_qws3(cols, rhs):
        n = len(cols)
        # Pick n pivot rows via Gaussian elimination
        mat = [[cols[j][r] for j in range(n)] + [rhs[r]] for r in range(len(rhs))]
        piv_rows = []
        r = 0
        for c in range(n):
            piv = None
            for i in range(r, len(mat)):
                if not mat[i][c].is_zero():
                    piv = i
                    break
            assert piv is not None, "Singular matrix in QWS3 solve"
            mat[r], mat[piv] = mat[piv], mat[r]
            pv = mat[r][c]
            mat[r] = [x / pv for x in mat[r]]
            for i in range(len(mat)):
                if i != r and not mat[i][c].is_zero():
                    f = mat[i][c]
                    mat[i] = [mat[i][k] - f * mat[r][k] for k in range(n + 1)]
            r += 1
        # Verify residual rows are identically zero
        for i in range(n, len(mat)):
            assert mat[i][n].is_zero(), "Inconsistent system in QWS3 solve"
        return [mat[i][n] for i in range(n)]

    H0_2 = kron(H0, H0)
    cols2 = [kron(q, q) for q in (q0, q1, q2)]
    c2 = solve_exact_qws3(cols2, H0_2)
    check_decomposition_exact("|H_3>^2", H0_2, list(zip(c2, cols2)))

    H0_3 = kron(H0, H0_2)
    cols3 = [tensor_list([q, q, q]) for q in (q0, q1, q2, q3)]
    c3 = solve_exact_qws3(cols3, H0_3)
    check_decomposition_exact("|H_3>^3", H0_3, list(zip(c3, cols3)))
    print("  Hadamard |H_3>: chi(|H_3>^1)<=2, chi(|H_3>^2)<=3, chi(|H_3>^3)<=4  [ALL EXACT in Q(w,sqrt(3))]")

    # --- Qutrit T-state |T_0> = (1, z9, z9^{-1})^T over Q(z9) ---
    Z9_WPOW = (QZ9(1), Z9_W1, Z9_W2)
    T0 = [QZ9(1), Z9, Z9_INV]
    z0 = [QZ9(1), QZ9(0), QZ9(0)]
    z1 = [QZ9(0), QZ9(1), QZ9(0)]
    z2 = [QZ9(0), QZ9(0), QZ9(1)]
    verify_stabilizer_state("T3-e0", z0, [([0], [1], 0)], Z9_WPOW)
    verify_stabilizer_state("T3-e1", z1, [([0], [1], 2)], Z9_WPOW)
    verify_stabilizer_state("T3-e2", z2, [([0], [1], 1)], Z9_WPOW)
    check_decomposition_exact("|T_3>^1", T0, [(QZ9(1), z0), (Z9, z1), (Z9_INV, z2)])

    # |T_0>^2 = |t0> + z9 |t1> + z9^{-1} |t2>
    #   |t0> = |00> + |12> + |21>        (coset x + y = 0)
    #   |t1> = |01> + |10> + w^2 |22>    (coset x + y = 1)
    #   |t2> = |02> + |20> + w   |11>    (coset x + y = 2)
    t0 = [QZ9(0)] * 9
    t0[0 + 3*0] = QZ9(1); t0[1 + 3*2] = QZ9(1); t0[2 + 3*1] = QZ9(1)
    t1 = [QZ9(0)] * 9
    t1[0 + 3*1] = QZ9(1); t1[1 + 3*0] = QZ9(1); t1[2 + 3*2] = Z9_W2
    t2 = [QZ9(0)] * 9
    t2[0 + 3*2] = QZ9(1); t2[2 + 3*0] = QZ9(1); t2[1 + 3*1] = Z9_W1

    # Verify exact Pauli stabilizer generators for |t0>, |t1>, |t2>:
    # For |t0>: Z1 Z2 (x+y=0), X1 X2^2 (shifts x->x+1, y->y+2 preserving x+y)
    verify_stabilizer_state("T3^2-t0", t0, [([0, 0], [1, 1], 0), ([1, 2], [0, 0], 0)], Z9_WPOW)
    # For |t1>: w^2 Z1 Z2 (x+y=1 => w^{2+1}=1), and P = w^c X1 X2^2 Z1^b1 Z2^b2!
    # Check: (X1 X2^2) maps |01>->|10>, |10>->|22>, |22>->|01>.
    # Need phases: at |01> -> 1, at |10> -> w^2, at |22> -> w (so w^2*w=1)!
    # Try Z1^2: at |01> -> 1, at |10> -> w^2, at |22> -> w^4 = w!! EXACT!
    verify_stabilizer_state("T3^2-t1", t1, [([0, 0], [1, 1], 2), ([1, 2], [2, 0], 0)], Z9_WPOW)
    # For |t2>: w Z1 Z2 (x+y=2 => w^{1+2}=1), and (X1 X2^2) maps |02>->|11>, |11>->|20>, |20>->|02>.
    # Need phases: at |02> -> w, at |11> -> w^2 (w*w^2=1), at |20> -> 1!
    # Try w Z1: at |02> -> w, at |11> -> w^2, at |20> -> w^3 = 1!! EXACT!
    verify_stabilizer_state("T3^2-t2", t2, [([0, 0], [1, 1], 1), ([1, 2], [1, 0], 1)], Z9_WPOW)

    T0_2 = kron(T0, T0)
    check_decomposition_exact("|T_3>^2", T0_2, [(QZ9(1), t0), (Z9, t1), (Z9_INV, t2)])
    print("  Qutrit |T_3>: chi(|T_3>^1)<=3, chi(|T_3>^2)<=3  [ALL EXACT in Q(z9)]")


# =============================================================================
# 7. Adversarial Mutation Tests (Verifying Non-Vacuous Checks!)
# =============================================================================

def run_adversarial_mutations(m8_valid):
    print("\n=== [3] Adversarial Mutation Suite (ALL mutations MUST be rejected!) ===")
    rhs8 = build_norrell_target(8)

    # Mutation 1: Drop 1 term from the 36-term |N>^8 witness
    m8_dropped = m8_valid[:-1]
    assert len(m8_dropped) == 35
    assert eval_product_word_sum_fast(8, m8_dropped) != rhs8, "MUTATION 1 FAILED TO DETECT DROPPED TERM!"
    print("  [Mutation 1] Dropping 1 term from 36-term |N>^8 decomposition -> REJECTED as expected.")

    # Mutation 2: Perturb 1 coefficient by 1/1000
    m8_pert = list(m8_valid)
    c0, w0 = m8_pert[0]
    m8_pert[0] = (c0 + QW(Fraction(1, 1000)), w0)
    assert eval_product_word_sum_fast(8, m8_pert) != rhs8, "MUTATION 2 FAILED TO DETECT COEFF PERTURBATION!"
    print("  [Mutation 2] Perturbing 1 coefficient by 1/1000 -> REJECTED as expected.")

    # Mutation 3: Corrupt a stabilizer state phase (pass non-stabilizer |N_0> as stabilizer state)
    rejected = False
    try:
        verify_stabilizer_state("corrupt-N0", N0, [([1], [0], 0)], W_POW)
    except AssertionError:
        rejected = True
    assert rejected, "MUTATION 3 FAILED TO REJECT NON-STABILIZER STATE!"
    print("  [Mutation 3] Claiming non-stabilizer |N_0> is X-stabilized -> REJECTED as expected.")

    # Mutation 4: Claiming non-commuting Pauli generators {X, Z} stabilize a state
    rejected2 = False
    try:
        verify_stabilizer_state("corrupt-noncomm", kron(PLUS0, PLUS0), [([1, 0], [0, 0], 0), ([0, 0], [1, 0], 0)], W_POW)
    except AssertionError:
        rejected2 = True
    assert rejected2, "MUTATION 4 FAILED TO REJECT NON-COMMUTING GENERATORS!"
    print("  [Mutation 4] Non-commuting stabilizer generators {X1, Z1} -> REJECTED as expected.")


def main():
    t_start = time.time()
    m8 = verify_all_norrell()
    verify_other_orbits()
    run_adversarial_mutations(m8)
    print(f"\nALL EXACT ZERO-FLOAT UPPER-BOUND & MUTATION CHECKS SUCCEEDED ({time.time() - t_start:.2f}s).")


if __name__ == "__main__":
    main()
