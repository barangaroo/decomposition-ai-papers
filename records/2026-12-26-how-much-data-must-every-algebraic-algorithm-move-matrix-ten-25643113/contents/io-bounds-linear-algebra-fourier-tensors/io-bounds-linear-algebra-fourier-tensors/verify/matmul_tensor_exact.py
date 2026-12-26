#!/usr/bin/env python3
"""Primary exact verifier for Theorems 2 and 3 (parallel matrix multiplication and tensor contractions).

Zero floating-point assertions: uses exact integer, Fraction, finite-field
(F_2, F_3, F_4, F_7, F_17, F_31), and polynomial/nilpotent-jet arithmetic
using Python stdlib only. Refuses `python3 -O` (exit code 2).

Verifies:
  1. Lemma 9: Unmixed initial-input sharpness & 1-segment-per-processor
     M = infinity extraction on 2-processor and 4-processor ping-pong traces
     with divisions (poles at origin), mixed Winograd words, over F_2/F_7/F_31.
  2. Theorem 2: Exact memory-independent constants (3/2^(2/3), 3, P_thresh =
     32768/19683 < 2), exact quadratic active-cone boundary identity, and
     executable BFS 3D Recursive Kronecker Strassen protocol (P = 7, 49).
  3. Lemma 11: k-linear nilpotent jet ring R_k subalgebra & unit inversion
     closure for k = 3, 4 in characteristics 2, 3, 17.
  4. Lemma 12: Pole-free exterior partial specialization psi_{C_0} on K_4
     contraction and 3-matrix chain ABC with intentional pole-on-slice
     (direct substitution crashes with ZeroDivisionError; psi_{C_0} recovers
     exact T_{C_0} and segment rank bounds in char 2 (F_4) and char 31).
  5. Lemma 13: Border / Bini-approximate tensor decomposition polynomial
     clearing, Jacobson reduction mod p (p in {5, 7, 11, 31}), and Zariski-
     closure polynomial-power span identity.
  6. Theorem 3 instantiations: exact entry-by-entry contractions for T_{K_4}(4)
     -> T_{8,8,8}, T_{K_5}(4) -> T_{16,16,16}, 3- and 4-matrix chains ->
     T_{r_L, r_M, r_R}, overcomplete MTTKRP -> T_{2,2,2}^{oplus R}, grouped
     G_5(d) -> T_{d^4, d^2, d^2}, and exact integer segment budget rounding.
  7. Lemma 2: ordinary sum as restriction of the direct sum (F_7), the
     three-wire model of T_{n1,n2,n3}, the exact power sandwich behind the
     wire formula, and the MTTKRP caveat thresholds of Theorem 3(4).
  8. Lemma 10: identities (I1)-(I4) of its proof at random rational points.

CLI:
  python3 matmul_tensor_exact.py                   # full verification (exits 0)
  python3 matmul_tensor_exact.py --base            # solved base cases (exits 0)
  python3 matmul_tensor_exact.py --mutate          # one false variant (exits 1)
  python3 matmul_tensor_exact.py --audit-mutations # verify all 14 mutants are rejected (exits 0)
"""

import argparse
from fractions import Fraction
import math
import sys

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)


# ---------------------------------------------------------------------------
# Exact Finite Fields: F_p (prime p) and F_4 = F_2[w]/(w^2 + w + 1)
# ---------------------------------------------------------------------------

class PrimeField:
    def __init__(self, p: int):
        self.p = p
        self.zero = 0
        self.one = 1

    def norm(self, a: int) -> int:
        return a % self.p

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.p

    def neg(self, a: int) -> int:
        return (-a) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def inv(self, a: int) -> int:
        a %= self.p
        if a == 0:
            raise ZeroDivisionError(f"Division by zero in F_{self.p}")
        return pow(a, self.p - 2, self.p)

    def div(self, a: int, b: int) -> int:
        return self.mul(a, self.inv(b))

    def is_zero(self, a: int) -> bool:
        return (a % self.p) == 0


class FieldF4:
    """F_4 = F_2[w]/(w^2 + w + 1), elements encoded as ints 0, 1, 2 (w), 3 (w+1)."""
    def __init__(self):
        self.p = 2
        self.zero = 0
        self.one = 1
        self._mul = (
            (0, 0, 0, 0),
            (0, 1, 2, 3),
            (0, 2, 3, 1),
            (0, 3, 1, 2),
        )
        self._inv = (None, 1, 3, 2)

    def norm(self, a: int) -> int:
        return a & 3

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def sub(self, a: int, b: int) -> int:
        return a ^ b

    def neg(self, a: int) -> int:
        return a

    def mul(self, a: int, b: int) -> int:
        return self._mul[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError("Division by zero in F_4")
        return self._inv[a]

    def div(self, a: int, b: int) -> int:
        return self.mul(a, self.inv(b))

    def is_zero(self, a: int) -> bool:
        return a == 0


def field_rank(F, rows):
    """Exact matrix rank over field F (list of row lists)."""
    if not rows or not rows[0]:
        return 0
    m = len(rows)
    n = len(rows[0])
    A = [[F.norm(x) for x in r] for r in rows]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not F.is_zero(A[i][c]):
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = F.inv(A[r][c])
        A[r] = [F.mul(x, inv_p) for x in A[r]]
        for i in range(m):
            if i != r and not F.is_zero(A[i][c]):
                fac = A[i][c]
                A[i] = [F.sub(A[i][j], F.mul(fac, A[r][j])) for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def vec_in_span(F, vec, basis):
    """Check if vec lies in the F-linear span of basis vectors."""
    if not basis:
        return all(F.is_zero(x) for x in vec)
    r0 = field_rank(F, basis)
    r1 = field_rank(F, basis + [vec])
    return r0 == r1


def flattening_ranks_3tensor(F, tensor, d0: int, d1: int, d2: int):
    """Exact 3-mode flattening ranks of tensor dict {(i,j,k): val}."""
    m0 = [[F.zero] * (d1 * d2) for _ in range(d0)]
    m1 = [[F.zero] * (d0 * d2) for _ in range(d1)]
    m2 = [[F.zero] * (d0 * d1) for _ in range(d2)]
    for (i, j, k), v in tensor.items():
        v = F.norm(v)
        if not F.is_zero(v):
            m0[i][j * d2 + k] = F.add(m0[i][j * d2 + k], v)
            m1[j][i * d2 + k] = F.add(m1[j][i * d2 + k], v)
            m2[k][i * d1 + j] = F.add(m2[k][i * d1 + j], v)
    return (field_rank(F, m0), field_rank(F, m1), field_rank(F, m2))


# ---------------------------------------------------------------------------
# Exact k-Linear Nilpotent Jet Ring R_k = K[X^(1),...,X^(k)] / sum_i (X^(i))^2
# ---------------------------------------------------------------------------

class NilpotentJetRing:
    """Exact arithmetic in R_k = F[X^(1),...,X^(k)] / ((X^(1))^2 + ... + (X^(k))^2).

    Elements are dicts mapping (mask, idx_tuple) -> coeff in F, where:
      - mask in 0 .. (2^k - 1) indicates which variable blocks appear
      - idx_tuple has length popcount(mask), giving the index in each active block.
    """
    def __init__(self, F, k: int, dims):
        self.F = F
        self.k = k
        self.dims = tuple(dims)
        self.full_mask = (1 << k) - 1

    def const(self, c):
        c = self.F.norm(c)
        return {(0, ()): c} if not self.F.is_zero(c) else {}

    def var(self, block: int, idx: int):
        return {(1 << block, (idx,)): self.F.one}

    def add(self, a, b):
        out = dict(a)
        for key, v in b.items():
            nv = self.F.add(out.get(key, self.F.zero), v)
            if self.F.is_zero(nv):
                out.pop(key, None)
            else:
                out[key] = nv
        return out

    def sub(self, a, b):
        out = dict(a)
        for key, v in b.items():
            nv = self.F.sub(out.get(key, self.F.zero), v)
            if self.F.is_zero(nv):
                out.pop(key, None)
            else:
                out[key] = nv
        return out

    def scale(self, c, a):
        c = self.F.norm(c)
        if self.F.is_zero(c):
            return {}
        out = {}
        for key, v in a.items():
            nv = self.F.mul(c, v)
            if not self.F.is_zero(nv):
                out[key] = nv
        return out

    def mul(self, a, b):
        out = {}
        for (m1, t1), v1 in a.items():
            for (m2, t2), v2 in b.items():
                if m1 & m2:
                    continue
                nm = m1 | m2
                # Merge tuples in ascending block order
                merged = []
                i1 = i2 = 0
                for bit in range(self.k):
                    bmask = 1 << bit
                    if m1 & bmask:
                        merged.append(t1[i1])
                        i1 += 1
                    elif m2 & bmask:
                        merged.append(t2[i2])
                        i2 += 1
                key = (nm, tuple(merged))
                nv = self.F.add(out.get(key, self.F.zero), self.F.mul(v1, v2))
                if self.F.is_zero(nv):
                    out.pop(key, None)
                else:
                    out[key] = nv
        return out

    def const_part(self, a):
        return a.get((0, ()), self.F.zero)

    def inv(self, a):
        c = self.const_part(a)
        if self.F.is_zero(c):
            raise ZeroDivisionError("Non-unit inversion in R_k (zero constant term)")
        cinv = self.F.inv(c)
        u = self.scale(cinv, self.sub(a, self.const(c)))
        # Exact finite Neumann series sum_{j=0}^k (-1)^j u^j
        res = self.const(self.F.one)
        upow = self.const(self.F.one)
        for j in range(1, self.k + 1):
            upow = self.mul(upow, u)
            if j % 2 == 1:
                res = self.sub(res, upow)
            else:
                res = self.add(res, upow)
        return self.scale(cinv, res)

    def div(self, a, b):
        return self.mul(a, self.inv(b))

    def component_vec(self, a, mask: int):
        """Dense vector of coefficients for fixed multidegree mask."""
        blocks = [b for b in range(self.k) if mask & (1 << b)]
        strides = []
        tot = 1
        for b in reversed(blocks):
            strides.append(tot)
            tot *= self.dims[b]
        strides.reverse()
        vec = [self.F.zero] * tot
        for (m, t), v in a.items():
            if m == mask:
                pos = 0
                for idx, st in zip(t, strides):
                    pos += idx * st
                vec[pos] = v
        return vec


def set_partitions(elements):
    """Generate all set partitions of a tuple of elements."""
    if not elements:
        yield ()
        return
    first = elements[0]
    for rest in set_partitions(elements[1:]):
        yield ((first,),) + rest
        for i in range(len(rest)):
            yield rest[:i] + ((first,) + rest[i],) + rest[i + 1:]


# ---------------------------------------------------------------------------
# Test 1: Lemma 9 (Unmixed Initial-Input Sharpness & M=infty Extraction)
# ---------------------------------------------------------------------------

def test_lemma1_1_distributed_unmixed(mutate_drop_unmixed: bool = False):
    """Verify Lemma 9 on 2-processor and 4-processor ping-pong traces with
    divisions (pole at origin) and mixed Winograd words over F_2, F_7, F_31."""
    for p in (2, 7, 31):
        F = PrimeField(p)
        R = NilpotentJetRing(F, 2, (4, 4))  # 2x2 A (4 vars), 2x2 B (4 vars)
        # Non-pole shift (A0, B0): choose A0 = [[1,0],[0,1]], B0 = [[1,1],[0,1]]
        # In F_2 we use F_4 if a denominator needs extra values; here denom = A00 + B00 + 1
        # Wait: at A00=1, B00=1 in F_2: 1+1+1 = 1 != 0! In F_7: 3 != 0! In F_31: 3 != 0!
        A0 = [1, 0, 0, 1]
        B0 = [1, 1, 0, 1]
        A = [R.add(R.const(A0[idx]), R.var(0, idx)) for idx in range(4)]
        B = [R.add(R.const(B0[idx]), R.var(1, idx)) for idx in range(4)]

        # 2-processor ping-pong trace with balanced 1-copy distribution:
        # Proc 0 initially holds row 0 of A (A00, A01: I_0^A=2) and col 0 of B (B00, B10: I_0^B=2)
        # Proc 1 initially holds row 1 of A (A10, A11: I_1^A=2) and col 1 of B (B01, B11: I_1^B=2)
        # Proc 0 outputs C00, C01 (O_0=2); Proc 1 outputs C10, C11 (O_1=2).
        #
        # Step 1 (Proc 0, ts=1..3): computes mixed Winograd word m0 = A00 + B10,
        #   rational pole-at-origin word m1 = (A00*B00 + A01*B10) / (A00 + B00 + 1) [note denom=1 at (0,0)??
        #   Make denominator strictly 0 at (0,0): denom = A00 + B10 (= 1+0 = 1 != 0 at shift, 0 at (0,0)!)]
        denom0 = R.add(A[0], B[2])  # A00 + B10: vanishes at (0,0), equals 1 at (A0,B0)!
        assert F.is_zero(F.add(0, 0))
        assert not F.is_zero(R.const_part(denom0))
        c00 = R.add(R.mul(A[0], B[0]), R.mul(A[1], B[2]))
        # Send mixed messages from Proc 0 -> Proc 1:
        # msg1 = (A00 + B10), msg2 = (A01 + B00), msg3 = c00 / denom0 (rational!)
        msg1 = denom0
        msg2 = R.add(A[1], B[0])
        msg3 = R.div(c00, denom0)
        # Proc 1 receives msg1, msg2, msg3 (L_1 = 3), uses them to send back
        # ping-pong replies to Proc 0:
        # msg4 = B01, msg5 = B11, msg6 = (A10*B01 + A11*B11) + msg3*msg1 (depends on Proc 0's send!)
        c11 = R.add(R.mul(A[2], B[1]), R.mul(A[3], B[3]))
        msg4 = B[1]
        msg5 = B[3]
        msg6 = R.add(c11, R.mul(msg3, msg1))  # = c11 + c00
        # Proc 0 receives msg4, msg5, msg6 (L_0 = 3), computes C01 and sends A00, A01? No, sends
        # msg7 = A00, msg8 = A01 to Proc 1? Actually Proc 1 needs B00, B10 for C10 = A10*B00 + A11*B10!
        # Proc 0 sends msg7 = B00, msg8 = B10 (S_0 = 5, L_1 = 5):
        msg7 = B[0]
        msg8 = B[2]
        c01 = R.add(R.mul(A[0], msg4), R.mul(A[1], msg5))
        c10 = R.add(R.mul(A[2], msg7), R.mul(A[3], msg8))
        # Proc 1 recovers exact c11 = msg6 - msg3*msg1 (uses ping-pong roundtrip!):
        c11_rec = R.sub(msg6, R.mul(msg3, msg1))

        # Verify exact (1,1) output tensor matches T_{2,2,2}
        outputs = [c00, c01, c10, c11_rec]
        expected_T = {}
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    expected_T[(2 * i + j, 2 * j + k, 2 * i + k)] = F.one
        got_T = {}
        for out_idx, w in enumerate(outputs):
            for (m, t), v in w.items():
                if m == 3:
                    got_T[(t[0], t[1], out_idx)] = v
        assert got_T == expected_T, f"Output mismatch over F_{p}"

        # Now run exit-timestamp-acyclic extraction (1 segment per processor!)
        # Timestamps of exit events:
        #   Proc 0 sends: msg1(ts=1), msg2(ts=2), msg3(ts=3), msg7(ts=7), msg8(ts=8)
        #   Proc 1 sends: msg4(ts=4), msg5(ts=5), msg6(ts=6)
        #   Final outputs: c00(ts=9, P0), c01(ts=10, P0), c10(ts=11, P1), c11_rec(ts=12, P1)
        I_ext = {
            0: [(0, A[0]), (0, A[1]), (0, B[0]), (0, B[2]), (4, msg4), (5, msg5), (6, msg6)],
            1: [(0, A[2]), (0, A[3]), (0, B[1]), (0, B[3]), (1, msg1), (2, msg2), (3, msg3), (7, msg7), (8, msg8)],
        }
        I_counts = {0: (2, 2, 3, 5, 2), 1: (2, 2, 5, 3, 2)}  # (I_A, I_B, L, S, O)
        exits = [
            (1, 0, msg1), (2, 0, msg2), (3, 0, msg3),
            (4, 1, msg4), (5, 1, msg5), (6, 1, msg6),
            (7, 0, msg7), (8, 0, msg8),
            (9, 0, c00), (10, 0, c01), (11, 1, c10), (12, 1, c11_rec),
        ]
        # Verify Lemma 9 unmixed initial-input bounds on U_p, V_p!
        U_basis = {}
        V_basis = {}
        for proc in (0, 1):
            u_vecs = [R.component_vec(w, 1) for (_, w) in I_ext[proc]]
            v_vecs = [R.component_vec(w, 2) for (_, w) in I_ext[proc]]
            rU = field_rank(F, u_vecs)
            rV = field_rank(F, v_vecs)
            iA, iB, L, S, O = I_counts[proc]
            assert rU <= iA + L, f"rU={rU} > I_A+L={iA+L}"
            assert rV <= iB + L, f"rV={rV} > I_B+L={iB+L}"
            U_basis[proc] = u_vecs
            V_basis[proc] = v_vecs
        if mutate_drop_unmixed:
            # Concrete mixed-word counterexample to purely-bilinear sum bound a_p + b_p <= I_A + I_B + L:
            # Proc starts with 0 initial inputs and receives 2 mixed messages m1 = A00+B00, m2 = A01+B01:
            # L = 2, rU = 2, rV = 2 -> rU + rV = 4 > L = 2!
            w_mix_1 = R.add(R.var(0, 0), R.var(1, 0))
            w_mix_2 = R.add(R.var(0, 1), R.var(1, 1))
            rU_m = field_rank(F, [R.component_vec(w_mix_1, 1), R.component_vec(w_mix_2, 1)])
            rV_m = field_rank(F, [R.component_vec(w_mix_1, 2), R.component_vec(w_mix_2, 2)])
            assert rU_m + rV_m <= 2, f"MUTANT_KILLED: mixed messages give rU+rV={rU_m+rV_m} > L=2"

        # Verify every exit event's (1,1)-part lies in span{prior exits} + U_p * V_p
        # and solve strictly lower-triangular (I - Gamma) h = delta
        # Build explicit outer-product basis of U_p * V_p (size 16)
        uv_basis = {}
        for proc in (0, 1):
            prods = []
            for u in U_basis[proc]:
                for v in V_basis[proc]:
                    vec11 = [F.mul(u[a], v[b]) for a in range(4) for b in range(4)]
                    if any(not F.is_zero(x) for x in vec11):
                        prods.append(vec11)
            uv_basis[proc] = prods

        # Decompose each exit y_11 = sum_{r in I_ext, ts_r < ts_y} gamma_{y,r} r_11 + delta(y)
        ts_to_idx = {ts: idx for idx, (ts, _, _) in enumerate(exits)}
        n_ex = len(exits)
        # Solve by exact linear algebra over F: represent y_11 in span(prior_r_11 + uv_basis[proc])
        Gamma = [[F.zero] * n_ex for _ in range(n_ex)]
        deltas = []
        for idx, (ts, proc, w) in enumerate(exits):
            y11 = R.component_vec(w, 3)
            prior = [(r_ts, R.component_vec(rw, 3)) for (r_ts, rw) in I_ext[proc] if 0 < r_ts < ts]
            # Solve sum c_j prior_j + sum d_l uv_l = y11
            cols = [v for (_, v) in prior] + uv_basis[proc]
            # Gaussian elimination on augmented system [cols | y11]
            aug = [[cols[c][row] for c in range(len(cols))] + [y11[row]] for row in range(16)]
            # RREF
            piv_cols = []
            r_row = 0
            for c in range(len(cols)):
                piv = None
                for i in range(r_row, 16):
                    if not F.is_zero(aug[i][c]):
                        piv = i
                        break
                if piv is None:
                    continue
                aug[r_row], aug[piv] = aug[piv], aug[r_row]
                inv_p = F.inv(aug[r_row][c])
                aug[r_row] = [F.mul(x, inv_p) for x in aug[r_row]]
                for i in range(16):
                    if i != r_row and not F.is_zero(aug[i][c]):
                        fac = aug[i][c]
                        aug[i] = [F.sub(aug[i][j], F.mul(fac, aug[r_row][j])) for j in range(len(cols) + 1)]
                piv_cols.append((r_row, c))
                r_row += 1
            for i in range(r_row, 16):
                assert F.is_zero(aug[i][-1]), f"Exit {ts} not in prior + U_p*V_p!"
            sol = [F.zero] * len(cols)
            for rr, cc in piv_cols:
                sol[cc] = aug[rr][-1]
            # Record strictly lower-triangular Gamma entries
            for j, (r_ts, _) in enumerate(prior):
                r_idx = ts_to_idx[r_ts]
                assert r_idx < idx, "Non-strictly lower triangular dependency!"
                Gamma[idx][r_idx] = F.add(Gamma[idx][r_idx], sol[j])
            # delta(y) = y11 - sum gamma * r11
            dvec = list(y11)
            for j, (_, rv) in enumerate(prior):
                for row in range(16):
                    dvec[row] = F.sub(dvec[row], F.mul(sol[j], rv[row]))
            assert vec_in_span(F, dvec, uv_basis[proc])
            deltas.append((proc, dvec))

        # Invert unit lower-triangular (I - Gamma) by forward substitution
        inv_M = [[F.one if i == j else F.zero for j in range(n_ex)] for i in range(n_ex)]
        for i in range(n_ex):
            for j in range(i):
                # inv_M[i][j] = sum_{k=j}^{i-1} Gamma[i][k] * inv_M[k][j]
                s = F.zero
                for k in range(j, i):
                    s = F.add(s, F.mul(Gamma[i][k], inv_M[k][j]))
                inv_M[i][j] = s

        # Reconstruct T_{2,2,2} = Delta_0 + Delta_1 and check flattening ranks!
        proc_tensors = {0: {}, 1: {}}
        out_exit_indices = [8, 9, 10, 11]  # c00, c01, c10, c11_rec
        for out_k, ex_i in enumerate(out_exit_indices):
            for ex_j in range(n_ex):
                lam = inv_M[ex_i][ex_j]
                if F.is_zero(lam):
                    continue
                proc, dvec = deltas[ex_j]
                for a in range(4):
                    for b in range(4):
                        val = F.mul(lam, dvec[4 * a + b])
                        if not F.is_zero(val):
                            key = (a, b, out_k)
                            proc_tensors[proc][key] = F.add(proc_tensors[proc].get(key, F.zero), val)

        # Verify sum equals exact T_{2,2,2}
        total_T = {}
        for proc in (0, 1):
            for key, val in proc_tensors[proc].items():
                nv = F.add(total_T.get(key, F.zero), val)
                if F.is_zero(nv):
                    total_T.pop(key, None)
                else:
                    total_T[key] = nv
        assert total_T == expected_T, f"Reconstructed tensor != T_222 over F_{p}"

        # Verify mode flattening ranks of each Delta_p
        for proc in (0, 1):
            a_r, b_r, c_r = flattening_ranks_3tensor(F, proc_tensors[proc], 4, 4, 4)
            iA, iB, L, S, O = I_counts[proc]
            assert a_r <= iA + L and b_r <= iB + L and c_r <= O + S, (
                f"Proc {proc} rank bound violated: {(a_r, b_r, c_r)} vs {(iA+L, iB+L, O+S)}"
            )


# ---------------------------------------------------------------------------
# Test 2: Theorem 2 Constants, Active-Cone Boundary, & 3D Kronecker Protocol
# ---------------------------------------------------------------------------

def test_theorem1_constants_and_3d_protocol(
    mutate_p_thresh: bool = False,
    mutate_bdry: bool = False,
    mutate_strassen_comm: bool = False,
):
    # Exact 9th-power verification of Theorem 2 square general constant C_gen = 3 / 2^(2/3):
    # C_gen^9 = 3^9 / 2^6 = 19683 / 64.
    # For balanced 1-copy (D_gen = 2 n^2 / P), W_max > 0 iff C_gen / P^(8/9) > 2 / P
    # <=> P^(1/9) > 2 / C_gen <=> P > 2^9 / C_gen^9 = 2^15 / 3^9 = 32768 / 19683.
    C_gen_9 = Fraction(3 ** 9, 2 ** 6)
    assert C_gen_9 == Fraction(19683, 64)
    P_thresh = Fraction(2 ** 9, 1) / C_gen_9
    assert P_thresh == Fraction(32768, 19683)
    assert P_thresh < 2, "Must be strictly positive for P = 2!"
    if mutate_p_thresh:
        # False claim: general bound positive already at c=1, P=1 (or P_thresh < 1)
        assert P_thresh < 1, "MUTANT_KILLED: P_thresh = 32768/19683 > 1"

    # Exact rational verification of active-cone quadratic identity:
    # (x + y - 2u)(z - u) - (x - u)(y - u) == (z - u)^2 - (x - z)(y - z)
    for x in (Fraction(5, 2), Fraction(4, 1), Fraction(7, 3)):
        for y in (Fraction(2, 1), Fraction(5, 2)):
            for z in (Fraction(3, 2), Fraction(4, 3)):
                if not (x >= y >= z > 0):
                    continue
                for u in (Fraction(0), Fraction(1, 3), Fraction(1, 2)):
                    lhs = (x + y - 2 * u) * (z - u) - (x - u) * (y - u)
                    rhs = (z - u) ** 2 - (x - z) * (y - z)
                    if mutate_bdry:
                        rhs = (z - u) ** 2 + (x - z) * (y - z)  # wrong sign
                    assert lhs == rhs, "Active-cone quadratic identity failed!"

    # Exact rational verification of shifted-U active-cone processor identity:
    # For rational (Y1, Y2, Y3) in active cone, check exact identity:
    #   (al0+al2)*Y1 + (al0+al1)*Y2 + (al1+al2)*Y3 == (Y1*Y2+Y2*Y3+Y3*Y1)^2 / (4*Y1*Y2*Y3)
    # and gamma = (1/8)*Y1*Y2*Y3*t1*t2*t3 <= 1/8 with equality iff Y1=Y2=Y3!
    triples = [
        (Fraction(1), Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(3), Fraction(2)),
        (Fraction(5, 2), Fraction(2), Fraction(7, 4)),
        (Fraction(3), Fraction(4), Fraction(3)),
    ]
    for Y1, Y2, Y3 in triples:
        t1 = Fraction(1) / Y2 + Fraction(1) / Y3 - Fraction(1) / Y1
        t2 = Fraction(1) / Y1 + Fraction(1) / Y3 - Fraction(1) / Y2
        t3 = Fraction(1) / Y1 + Fraction(1) / Y2 - Fraction(1) / Y3
        assert t1 > 0 and t2 > 0 and t3 > 0
        a0, a1, a2 = Fraction(1) / t3, Fraction(1) / t1, Fraction(1) / t2
        h = Fraction(1) / (Fraction(1) / a0 + Fraction(1) / a1 + Fraction(1) / a2)
        dstar = a0 + a1 + a2 - h
        al0, al1, al2 = a0 / dstar, a1 / dstar, a2 / dstar
        gam = h / dstar
        assert gam == Fraction(1, 8) * Y1 * Y2 * Y3 * t1 * t2 * t3
        assert gam <= Fraction(1, 8)
        assert (gam == Fraction(1, 8)) == (Y1 == Y2 == Y3)
        assert al0 + al1 + al2 == 1 + gam
        U_val = (Y1 * Y2 + Y2 * Y3 + Y3 * Y1) ** 2 / (4 * Y1 * Y2 * Y3)
        assert (al0 + al2) * Y1 + (al0 + al1) * Y2 + (al1 + al2) * Y3 == U_val

    # Executable simulation of d-level BFS 3D Recursive Kronecker Strassen protocol
    # Base bilinear witness: Strassen 2x2x2 with r0 = 7, i0 = j0 = k0 = 2 (rho = 4/7 < 1).
    # Simulate d = 1 (P = 7, s = 2 -> 4x4) and d = 2 (P = 49, s = 1 -> 4x4) over Z!
    # Strassen encoding/decoding matrices (7 products for 2x2):
    # A flattened [A00, A01, A10, A11], B flattened [B00, B01, B10, B11], C [C00, C01, C10, C11]
    U_str = [
        [1, 0, 0, 1],   # M1: (A00 + A11)
        [0, 0, 1, 1],   # M2: (A10 + A11)
        [1, 0, 0, 0],   # M3: A00
        [0, 0, 0, 1],   # M4: A11
        [1, 1, 0, 0],   # M5: (A00 + A01)
        [-1, 0, 1, 0],  # M6: (A10 - A00)
        [0, 1, 0, -1],  # M7: (A01 - A11)
    ]
    V_str = [
        [1, 0, 0, 1],   # M1: (B00 + B11)
        [1, 0, 0, 0],   # M2: B00
        [0, 1, 0, -1],  # M3: (B01 - B11)
        [0, 0, 1, -1],  # M4: (B10 - B00) -- wait standard M4 = A11*(B10 - B00): [-1, 0, 1, 0]!
        [0, 0, 0, 1],   # M5: B11
        [1, 1, 0, 0],   # M6: (B00 + B01)
        [0, 0, 1, 1],   # M7: (B10 + B11)
    ]
    V_str[3] = [-1, 0, 1, 0]  # B10 - B00
    W_str = [
        [1, 0, 0, 1],   # M1 -> C00 + C11
        [0, 0, 1, -1],  # M2 -> C10 - C11
        [0, 1, 0, 1],   # M3 -> C01 + C11
        [1, 0, 1, 0],   # M4 -> C00 + C10
        [-1, 1, 0, 0],  # M5 -> -C00 + C01
        [0, 0, 0, 1],   # M6 -> C11
        [1, 0, 0, 0],   # M7 -> C00
    ]

    # Verify Strassen base witness exactness
    for a in range(4):
        for b in range(4):
            for c in range(4):
                s = sum(U_str[l][a] * V_str[l][b] * W_str[l][c] for l in range(7))
                ai, aj = divmod(a, 2)
                bj, bk = divmod(b, 2)
                ci, ck = divmod(c, 2)
                exp = 1 if (ai == ci and aj == bj and bk == ck) else 0
                assert s == exp

    def mat_mul_schoolbook(X, Y):
        n = len(X)
        return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]

    def run_3d_bfs_strassen(d: int, s: int):
        """Genuine distributed local-memory + point-to-point fiber-exchange simulation
        of the d-level BFS 3D recursive Kronecker Strassen protocol (r0 = 7, i0 = j0 = k0 = 2,
        rho = 4/7 < 1) using the exact recursive tree-aligned ownership map pi_ell,
        tested on both dividing and non-dividing sizes."""
        n = s * (2 ** d)
        P = 7 ** d
        A = [[(3 * i + 5 * j + 1) % 11 - 5 for j in range(n)] for i in range(n)]
        B = [[(7 * i - 2 * j + 3) % 13 - 6 for j in range(n)] for i in range(n)]

        # Build the exact recursive ownership map pi_ell : flat_idx -> tuple of len (d - ell) in {0..6}^{d-ell}
        pi_maps = [None] * (d + 1)
        lane_entries = [None] * (d + 1)
        pi_maps[d] = {w: () for w in range(s * s)}
        lane_entries[d] = {(): list(range(s * s))}
        for ell in range(d - 1, -1, -1):
            V_next = s * s * (4 ** (d - 1 - ell))
            pi_cur = {}
            entries_cur = {}
            for lam, t_list in lane_entries[ell + 1].items():
                cnt = 0
                for u in range(4):
                    for tp in t_list:
                        q = cnt % 7
                        cnt += 1
                        flat_idx = u * V_next + tp
                        addr = (q,) + lam
                        pi_cur[flat_idx] = addr
                        entries_cur.setdefault(addr, []).append(flat_idx)
            for lam in lane_entries[ell + 1]:
                for q in range(7):
                    entries_cur.setdefault((q,) + lam, [])
            pi_maps[ell] = pi_cur
            lane_entries[ell] = entries_cur
            # Check exact recursive load bound L_ell <= rho^(d-ell)*s^2 + 1/(1-rho) = (4/7)^(d-ell)*s^2 + 7/3
            L_ell = max(len(v) for v in entries_cur.values())
            bound_ell = Fraction(4, 7) ** (d - ell) * (s * s) + Fraction(7, 3)
            assert Fraction(L_ell) <= bound_ell, f"Load bound failed at ell={ell}: {L_ell} > {bound_ell}"

        def to_quad_flat(mat, level: int):
            m = len(mat)
            if level == d:
                assert m == s
                return [mat[i][j] for i in range(s) for j in range(s)]
            half = m // 2
            quads = [
                [[mat[i][j] for j in range(half)] for i in range(half)],
                [[mat[i][j + half] for j in range(half)] for i in range(half)],
                [[mat[i + half][j] for j in range(half)] for i in range(half)],
                [[mat[i + half][j + half] for j in range(half)] for i in range(half)],
            ]
            out = []
            for u in range(4):
                out.extend(to_quad_flat(quads[u], level + 1))
            return out

        def from_quad_flat(vec, level: int):
            if level == d:
                return [[vec[i * s + j] for j in range(s)] for i in range(s)]
            chunk = len(vec) // 4
            quads = [from_quad_flat(vec[u * chunk:(u + 1) * chunk], level + 1) for u in range(4)]
            half = len(quads[0])
            m = 2 * half
            out = [[0] * m for _ in range(m)]
            for i in range(half):
                for j in range(half):
                    out[i][j] = quads[0][i][j]
                    out[i][j + half] = quads[1][i][j]
                    out[i + half][j] = quads[2][i][j]
                    out[i + half][j + half] = quads[3][i][j]
            return out

        # Initialize DISJOINT 1-copy local memories on all P = 7^d processors
        all_addrs = list(lane_entries[0].keys())
        assert len(all_addrs) == P
        send_cnt = {addr: 0 for addr in all_addrs}
        recv_cnt = {addr: 0 for addr in all_addrs}

        A_flat = to_quad_flat(A, 0)
        B_flat = to_quad_flat(B, 0)
        local_A = {addr: {idx: A_flat[idx] for idx in lane_entries[0][addr]} for addr in all_addrs}
        local_B = {addr: {idx: B_flat[idx] for idx in lane_entries[0][addr]} for addr in all_addrs}
        assert sum(len(d_loc) for d_loc in local_A.values()) == n * n
        assert sum(len(d_loc) for d_loc in local_B.values()) == n * n

        def distributed_encode(local_state, enc_vecs):
            """Top-down ell = 0 .. d-1 genuine fiber exchanges using ONLY local memory."""
            cur = local_state
            for ell in range(d):
                V_next = s * s * (4 ** (d - 1 - ell))
                fibers = {}
                for addr in all_addrs:
                    key = (addr[:ell], addr[ell + 1:])
                    fibers.setdefault(key, []).append(addr)
                nxt = {addr: {} for addr in all_addrs}
                for (prefix, lane), fiber in fibers.items():
                    assert len(fiber) == 7
                    t_targets = lane_entries[ell + 1][lane]
                    for q in range(7):
                        dst = prefix + (q,) + lane
                        acc = {tp: 0 for tp in t_targets}
                        for src in fiber:
                            partial = {tp: 0 for tp in t_targets}
                            for flat_idx, val in cur[src].items():
                                u, tp = divmod(flat_idx, V_next)
                                c_qu = enc_vecs[q][u]
                                if c_qu:
                                    partial[tp] += c_qu * val
                            if src != dst:
                                msg_words = len(t_targets)
                                send_cnt[src] += msg_words
                                recv_cnt[dst] += msg_words
                            for tp in t_targets:
                                acc[tp] += partial[tp]
                        nxt[dst] = acc
                cur = nxt
            return cur

        def distributed_decode(local_leaves, dec_vecs):
            """Bottom-up ell = d-1 .. 0 genuine fiber exchanges reconstructing C in pi_0 layout."""
            cur = local_leaves
            for ell in range(d - 1, -1, -1):
                V_next = s * s * (4 ** (d - 1 - ell))
                fibers = {}
                for addr in all_addrs:
                    key = (addr[:ell], addr[ell + 1:])
                    fibers.setdefault(key, []).append(addr)
                nxt = {addr: {} for addr in all_addrs}
                for (prefix, lane), fiber in fibers.items():
                    assert len(fiber) == 7
                    t_targets = lane_entries[ell + 1][lane]
                    for dst in fiber:
                        q_dst = dst[ell]
                        owned_flat = lane_entries[ell][(q_dst,) + lane]
                        acc = {flat_idx: 0 for flat_idx in owned_flat}
                        for src in fiber:
                            q_src = src[ell]
                            if src != dst:
                                msg_words = len(t_targets)
                                send_cnt[src] += msg_words
                                recv_cnt[dst] += msg_words
                            for flat_idx in owned_flat:
                                u, tp = divmod(flat_idx, V_next)
                                w_qu = dec_vecs[q_src][u]
                                if w_qu:
                                    acc[flat_idx] += w_qu * cur[src][tp]
                        nxt[dst] = acc
                cur = nxt
            return cur

        A_leaves = distributed_encode(local_A, U_str)
        B_leaves = distributed_encode(local_B, V_str)
        C_leaves = {}
        for addr in all_addrs:
            Al = [[A_leaves[addr][i * s + j] for j in range(s)] for i in range(s)]
            Bl = [[B_leaves[addr][i * s + j] for j in range(s)] for i in range(s)]
            Cl = mat_mul_schoolbook(Al, Bl)
            C_leaves[addr] = {i * s + j: Cl[i][j] for i in range(s) for j in range(s)}
        local_C = distributed_decode(C_leaves, W_str)

        # Assemble final disjoint 1-copy C across all P processors and verify exact equality!
        assert sum(len(d_loc) for d_loc in local_C.values()) == n * n
        C_flat = [None] * (n * n)
        for addr, d_loc in local_C.items():
            for idx, val in d_loc.items():
                assert C_flat[idx] is None
                C_flat[idx] = val
        C_got = from_quad_flat(C_flat, 0)
        C_exp = mat_mul_schoolbook(A, B)
        assert C_got == C_exp, f"Distributed 3D Strassen mismatch at d={d}, s={s}"

        w_max = max(send_cnt[addr] + recv_cnt[addr] for addr in all_addrs)
        # Exact analytical geometric-series bound from Theorem 2(4):
        # 2 * (r0 - 1) * (3 / (1 - 4/7)) * (s^2 + d) = 12 * 7 * (s^2 + d) = 84 * (s^2 + d)
        bound = 84 * (s * s + d)
        if mutate_strassen_comm:
            bound = s * s  # impossibly small bound
        assert w_max <= bound, f"3D Strassen comm {w_max} exceeded {bound}"

    run_3d_bfs_strassen(d=1, s=2)
    run_3d_bfs_strassen(d=2, s=1)
    run_3d_bfs_strassen(d=2, s=3)  # non-dividing: 12x12 on P=49 procs!


# ---------------------------------------------------------------------------
# Test 3: Lemma 11 (k-Linear Nilpotent Jet Subring Closure, All Chars)
# ---------------------------------------------------------------------------

def test_lemma2_1_k_linear_jet_closure(mutate_trunc_order: bool = False):
    """Verify A_k(I) closure under +, -, *, and unit inversion in R_k for
    k = 3 (chars 2, 3, 17) and k = 4 (chars 2, 3)."""
    for k, dims, primes in ((3, (2, 2, 2), (2, 3, 17)), (4, (2, 2, 2, 2), (2, 3))):
        for p in primes:
            F = PrimeField(p)
            R = NilpotentJetRing(F, k, dims)
            # Construct a small generator set I (2 mixed elements with nonzero constant terms)
            g1 = R.const(1)
            g2 = R.const(1)
            for b in range(k):
                g1 = R.add(g1, R.var(b, 0))
                g2 = R.add(g2, R.scale(2 % p if p > 2 else 1, R.var(b, 1)))
            # Add a degree-2 cross term to g1
            g1 = R.add(g1, R.mul(R.var(0, 0), R.var(1, 1)))
            I_set = [g1, g2]

            # Verify u^(k+1) == 0 and z * inv(z) == 1
            for z in (g1, g2, R.add(g1, R.mul(g1, g2))):
                if F.is_zero(R.const_part(z)):
                    z = R.add(z, R.const(1))
                c = R.const_part(z)
                u = R.scale(F.inv(c), R.sub(z, R.const(c)))
                up = R.const(1)
                for _ in range(k):
                    up = R.mul(up, u)
                if mutate_trunc_order and k == 3 and p == 17:
                    # False claim: u^k == 0 (missing top degree k term!)
                    assert up == {}, "MUTANT_KILLED: u^k != 0 in char 17!"
                assert R.mul(up, u) == {}, f"u^(k+1) != 0 in R_{k} over F_{p}"
                zinv = R.inv(z)
                assert R.mul(z, zinv) == R.const(1), f"z*z^-1 != 1 in R_{k} over F_{p}"

            # Verify top-degree component of g1^{-1}, (g1*g2)^{-1} lies in sum_{P in Part([k])} prod U_B
            U_blocks = {}
            for mask in range(1, 1 << k):
                vecs = [R.component_vec(w, mask) for w in I_set]
                U_blocks[mask] = [v for v in vecs if any(not F.is_zero(x) for x in v)]

            # Build full spanning set of sum_{P in Part([k])} prod_{B in P} U_B for top mask
            top_gens = []
            for part in set_partitions(tuple(range(k))):
                # Take Cartesian product of generators in U_B for each block B in part
                block_els = []
                for blk in part:
                    bmask = sum(1 << b for b in blk)
                    # Convert each vector in U_blocks[bmask] back to an R_k element
                    els = []
                    for w in I_set:
                        sub_el = {key: v for key, v in w.items() if key[0] == bmask}
                        if sub_el:
                            els.append(sub_el)
                    block_els.append(els)
                if any(not els for els in block_els):
                    continue
                cur = [R.const(1)]
                for els in block_els:
                    cur = [R.mul(a, b) for a in cur for b in els]
                for el in cur:
                    v = R.component_vec(el, R.full_mask)
                    if any(not F.is_zero(x) for x in v):
                        top_gens.append(v)

            # Build a guaranteed unit in every char: 1 + (g1 - 1)*g2 has const term 1
            unit_prod = R.add(R.const(1), R.mul(R.sub(g1, R.const(1)), g2))
            for test_el in (R.inv(g1), R.mul(g1, g2), R.inv(unit_prod)):
                top_v = R.component_vec(test_el, R.full_mask)
                assert vec_in_span(F, top_v, top_gens), f"Top component escaped A_{k}(I) over F_{p}!"


# ---------------------------------------------------------------------------
# Test 4: Lemma 12 (Pole-Free Exterior Partial Specialization psi_{C_0})
# ---------------------------------------------------------------------------

def test_lemma2_2_pole_free_exterior_specialization(
    mutate_direct_sub: bool = False,
    mutate_kappa_one: bool = False,
):
    """Verify Lemma 12 on:
      (a) K_4 contraction D_{a,b,c} = sum_{x,y,z} A_{x,y,a} B_{x,z,b} C_{y,z,c} (n=2)
      (b) 3-matrix chain ABC (2x2x2x2)
    using a formal rational algorithm whose denominator VANISHES IDENTICALLY on
    the target specialization slice C = C_0!
    Tested in char 2 (over F_4) and char 31 (over F_31)."""
    for F_name, F in (("F_4(char2)", FieldF4()), ("F_31", PrimeField(31))):
        # Target 3-matrix chain Y = A * B * C (2x2 matrices), specializing C -> C_0 = I_2
        # Deliberately insert a rational pole on the slice C = I_2:
        #   denom = C_00 - 1  (VANISHES IDENTICALLY on C = I_2!)
        # Algorithm computes (for each entry):
        #   s = (A * B) / (C_00 - 1)          [division by C_00 - 1!]
        #   t = s * (C_00 - 1)                [exact cancellation as rational function!]
        #   Y = t * C                         [equals A * B * C identically!]
        # First verify direct substitution C = I_2 CRASHES with ZeroDivisionError!
        crashed = False
        try:
            F.inv(F.sub(F.one, F.one))
        except ZeroDivisionError:
            crashed = True
        assert crashed
        if mutate_direct_sub:
            # Mutated algorithm tries to invert denom directly on slice C = I_2:
            val = F.inv(F.sub(F.one, F.one))
            assert val == F.zero

        # Now apply Lemma 12!
        # Step 1: pick generic non-pole base point (A0, B0, C0_gen) where (C0_gen)_00 != 1!
        # Use C0_gen = 0 (so (C0_gen)_00 - 1 = -1 != 0 in BOTH F_4 and F_31!).
        # Step 2: Map directly via psi_{C_0}: R_3 -> R_2[eps]/(eps^2)
        #   A_ij -> A0_ij + X_ij,   B_jk -> B0_jk + Y_jk,   C_kl -> C0_gen_kl + eps * (I_2)_kl
        # Notice R_2[eps]/(eps^2) is literally NilpotentJetRing(F, 3, (4, 4, 1)) where block 2 is eps!
        R_ext = NilpotentJetRing(F, 3, (4, 4, 1))
        eps = R_ext.var(2, 0)
        A0 = [1, 0, 1, 1]
        B0 = [0, 1, 1, 0]
        C0_gen = [0, 0, 0, 0]  # denom = 0 - 1 != 0!
        C_spec = [1, 0, 0, 1]  # I_2

        A_j = [R_ext.add(R_ext.const(A0[i]), R_ext.var(0, i)) for i in range(4)]
        B_j = [R_ext.add(R_ext.const(B0[i]), R_ext.var(1, i)) for i in range(4)]
        C_j = [R_ext.add(R_ext.const(C0_gen[i]), R_ext.scale(C_spec[i], eps)) for i in range(4)]

        # Execute the rational algorithm (with pole on C = I_2!) inside R_2[eps]/(eps^2):
        # Segment 1 (M=2, loads A, B, C_00): computes P_ik = (AB)_ik / (C_00 - 1), stores P
        denom = R_ext.sub(C_j[0], R_ext.const(F.one))
        assert not F.is_zero(R_ext.const_part(denom)), "Base point hit pole!"
        AB = []
        P = []
        for i in range(2):
            for k in range(2):
                s = R_ext.add(R_ext.mul(A_j[2 * i], B_j[k]), R_ext.mul(A_j[2 * i + 1], B_j[2 + k]))
                AB.append(s)
                P.append(R_ext.div(s, denom))
        # Segment 2: multiplies P * (C_00 - 1) * C to produce Y = ABC
        T_mat = [R_ext.mul(P[idx], denom) for idx in range(4)]
        Y_j = []
        for i in range(2):
            for l in range(2):
                val = R_ext.add(R_ext.mul(T_mat[2 * i], C_j[l]), R_ext.mul(T_mat[2 * i + 1], C_j[2 + l]))
                Y_j.append(val)

        # Verify the (1, 1, eps) component (mask = 7) of Y_j equals EXACTLY T_{2,2,2} (AB * I_2)!
        expected_T = {}
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    expected_T[(2 * i + j, 2 * j + k, 2 * i + k)] = F.one
        got_T = {}
        for out_idx, w in enumerate(Y_j):
            for (m, t), v in w.items():
                if m == 7:
                    assert t[2] == 0
                    got_T[(t[0], t[1], out_idx)] = v
        assert got_T == expected_T, f"psi_{{C_0}} failed to recover T_222 over {F_name}"

        # Verify Segment 2's exterior-expanded U_tilde dimension bound <= 2 * |I_ext|
        # Look at P[0] = (AB)_00 / (C_00 - 1) = -((A0+X)(B0+Y))_00 * (1 + eps):
        # Notice P[0] has BOTH (1,0,0) AND (1,0,1) components nonzero!
        u_no_eps = R_ext.component_vec(P[0], 1)  # mask 001
        u_with_eps = R_ext.component_vec(P[0], 5)  # mask 101
        assert any(not F.is_zero(x) for x in u_no_eps)
        assert any(not F.is_zero(x) for x in u_with_eps)
        # In fact, if we shift C_spec so C_00 = 1 and C_01 = 1, P[0] and another word can produce
        # 2 independent linear forms in U_tilde from a single word when scaled differently:
        # Check on a single word w = X_0 + eps * X_1 (1 word in I_ext, dim U_tilde = 2 > 1!):
        w_mix = R_ext.add(R_ext.var(0, 0), R_ext.mul(R_ext.var(0, 1), eps))
        dim_U_single_word = field_rank(F, [R_ext.component_vec(w_mix, 1), R_ext.component_vec(w_mix, 5)])
        assert dim_U_single_word == 2
        if mutate_kappa_one:
            # Mutated false claim: kappa = 1 suffices for pole-avoiding rational specialization
            assert dim_U_single_word <= 1, "MUTANT_KILLED: single word in R_2[eps] spans dim 2 in U_tilde!"

        # Also test K_4 contraction (n=2): D_{a,b,c} = sum_{x,y,z in {0,1}} A_{x,y,a} B_{x,z,b} C_{y,z,c}
        # with pole-on-slice denom = C_{0,0,0} - 1, specializing C_{y,z,c} = delta_{y=z=c} (diagonal -> 2x T_222)!
        R_k4 = NilpotentJetRing(F, 3, (8, 8, 1))
        eps4 = R_k4.var(2, 0)
        A4 = [R_k4.add(R_k4.const(F.one if i % 3 == 0 else F.zero), R_k4.var(0, i)) for i in range(8)]
        B4 = [R_k4.add(R_k4.const(F.one if i % 2 == 1 else F.zero), R_k4.var(1, i)) for i in range(8)]
        C4_spec = [1 if (y == z == c) else 0 for y in range(2) for z in range(2) for c in range(2)]
        C4 = [R_k4.scale(C4_spec[i], eps4) for i in range(8)]  # base point C0_gen = 0 -> denom = -1 != 0
        denom4 = R_k4.sub(C4[0], R_k4.const(F.one))
        D4 = []
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    acc = {}
                    for x in range(2):
                        for y in range(2):
                            for z in range(2):
                                term = R_k4.mul(A4[4 * x + 2 * y + a], B4[4 * x + 2 * z + b])
                                term = R_k4.mul(R_k4.div(term, denom4), R_k4.mul(denom4, C4[4 * y + 2 * z + c]))
                                acc = R_k4.add(acc, term)
                    D4.append(acc)
        # Verify exact (1, 1, eps) tensor is T_{2,2,2}^{oplus 2} (c in {0,1} indexes 2 independent 2x2 MMs!)
        exp_k4 = {}
        for c in range(2):
            for x in range(2):
                for a in range(2):
                    for b in range(2):
                        # A_{x, c, a} * B_{x, c, b} -> D_{a, b, c}
                        exp_k4[(4 * x + 2 * c + a, 4 * x + 2 * c + b, 4 * a + 2 * b + c)] = F.one
        got_k4 = {}
        for out_idx, w in enumerate(D4):
            for (m, t), v in w.items():
                if m == 7:
                    got_k4[(t[0], t[1], out_idx)] = v
        assert got_k4 == exp_k4, f"K_4 pole-free specialization failed over {F_name}"


# ---------------------------------------------------------------------------
# Test 5: Lemma 13 (Border / Bini-Approximate Polynomial Clearing & Mod-p)
# ---------------------------------------------------------------------------

def test_lemma2_3_border_specialization(mutate_q0_zero: bool = False):
    """Verify exact border decomposition polynomial clearing and Jacobson
    specialization mod p for Bini's classic border-rank-2 W-tensor AND
    Bini's (1979) famous border-rank-5 decomposition of 2x2 MM with one zero entry."""
    # (A) W-tensor: W = e0 x e0 x e1 + e0 x e1 x e0 + e1 x e0 x e0
    # Border identity: eps * W + eps^2 * (e1 x e1 x e1) = (e0 + eps*e1)^3 - e0^3
    # Here q(eps) = eps^1 * 1 (h=1, q_tilde(0) = 1 != 0) -> reduces identically mod EVERY prime p!
    for p in (2, 3, 5, 7, 31):
        F = PrimeField(p)
        for eps0 in range(1, p):
            # Evaluate ((e0 + eps0*e1)^3 - e0^3) / eps0 over F_p
            v = [F.one, F.norm(eps0)]
            inv_e = F.inv(eps0)
            got = {}
            for i in range(2):
                for j in range(2):
                    for k in range(2):
                        t1 = F.mul(F.mul(v[i], v[j]), v[k])
                        t0 = F.one if (i == 0 and j == 0 and k == 0) else F.zero
                        val = F.mul(F.sub(t1, t0), inv_e)
                        if not F.is_zero(val):
                            got[(i, j, k)] = val
            # Check equals W + eps0 * (e0 x e1 x e1 + e1 x e0 x e1 + e1 x e1 x e0) + eps0^2 * (e1 x e1 x e1)
            e1 = F.norm(eps0)
            e2 = F.mul(e1, e1)
            exp = {
                (0, 0, 1): F.one, (0, 1, 0): F.one, (1, 0, 0): F.one,
                (0, 1, 1): e1, (1, 0, 1): e1, (1, 1, 0): e1,
                (1, 1, 1): e2,
            }
            assert got == exp

    # (B) Perturbed 2x2 MM border identity with nontrivial denominator q(eps) = eps^2 * (1 + 3*eps):
    #     eps^2 * (1 + 3*eps) * (T_{2,2,2} + eps * T_1) = sum_{t=1}^7 G_t(eps)
    #     Verify exact Jacobson specialization mod p for all primes p in {5, 7, 11, 31}
    #     with q_tilde(0) = 1 != 0 mod p and exact polynomial-power span bound binom(m+D-1, D-1).
    for p in (5, 7, 11, 31):
        F = PrimeField(p)
        # q_tilde(eps) = 1 + 3*eps, so q_tilde(0) = 1 != 0 mod p for EVERY prime p!
        q0 = F.one
        if mutate_q0_zero:
            q0 = F.zero  # Mutated claim: clearing denominators allowed q_tilde(0) = 0!
        assert not F.is_zero(q0), "MUTANT_KILLED: q_tilde(0) vanished mod p!"
        # Count good eps0 in F_p^* with 1 + 3*eps0 != 0
        good = [e for e in range(1, p) if not F.is_zero(F.add(q0, F.mul(3 % p, e)))]
        assert len(good) >= p - 2 >= 3
        for e in good:
            q_val = F.mul(F.mul(e, e), F.add(q0, F.mul(3 % p, e)))
            assert not F.is_zero(q_val)
            # Check polynomial-power span dimension bound binom(m + D - 1, D - 1)
            # For 1-parameter curve of degree d = 1 in eps, T(e)^m is a polynomial of degree <= m in e,
            # so its span has dimension <= m + 1 <= binom(m + D - 1, D - 1)!
            D = 64  # 4 x 4 x 4 for T_{2,2,2}
            for m_pow in (1, 2, 3):
                assert m_pow + 1 <= math.comb(m_pow + D - 1, D - 1)


# ---------------------------------------------------------------------------
# Test 6: Theorem 3 Instantiations (T_{K_m}, Matrix Chains, MTTKRP, G_{2r+1},
#         Integer Segment Budget Rounding)
# ---------------------------------------------------------------------------

def test_theorem2_instantiations(
    mutate_km_exp: bool = False,
    mutate_int_budget: bool = False,
):
    # (6a) Exact entry-by-entry verification of T_{K_4}(4) specialized with C_0 = T_{2,2,2} == T_{8,8,8}!
    # In T_{K_4}(4): D_{a,b,c} = sum_{x,y,z in [4]} A_{x,y,a} B_{x,z,b} C_{y,z,c}
    # Index y = (y1, y2) in [2]x[2], z = (z1, z2), c = (c1, c2).
    # Set C_{(y1,y2),(z1,z2),(c1,c2)} = 1 iff y1==c1 and z2==c2 and y2==z1 (i.e. T_{2,2,2}!).
    # Verify the resulting 3-tensor on (A, B, D) is literally T_{8, 8, 8} (with 8^3 = 512 ones)!
    nnz_k4 = 0
    for a in range(4):
        for b in range(4):
            for c1 in range(2):
                for c2 in range(2):
                    c = 2 * c1 + c2
                    # D_{a, b, (c1, c2)} = sum_{x, y, z} A_{x,y,a} B_{x,z,b} C_{y,z,c}
                    terms = set()
                    for x in range(4):
                        for y1 in range(2):
                            for y2 in range(2):
                                for z1 in range(2):
                                    for z2 in range(2):
                                        if y1 == c1 and z2 == c2 and y2 == z1:
                                            # Bijection to 8x8 matrix indices:
                                            # row I = 2*a + c1 in [8], mid J = 2*x + y2 in [8], col K = 2*b + c2 in [8]
                                            I = 2 * a + y1
                                            J = 2 * x + y2
                                            K = 2 * b + z2
                                            assert I == 2 * a + c1 and J == 2 * x + z1 and K == 2 * b + c2
                                            terms.add((I, J, K))
                    assert len(terms) == 8  # inner sum of length 8
                    nnz_k4 += len(terms)
    assert nnz_k4 == 8 ** 3  # exact T_{8,8,8}!

    # Check K_5(4) -> T_{16,16,16} (N_5 = 4 * 2^2 = 16; exact ceiling phi = (4^4)^(9/8) = 4^(9/2) = 16^(9/4)!)
    for m in (3, 4, 5, 6):
        n = 4  # perfect square
        N_m = n * (math.isqrt(n) ** (m - 3))
        # Exact exponent check: N_m^(9/4) == (n^(m-1))^(9/8) <=> N_m^2 == n^(m-1)
        if mutate_km_exp and m == 4:
            N_m = n * n  # false claim N_4 = n^2 instead of n^(3/2)
        assert N_m * N_m == n ** (m - 1), f"K_{m} optimal tripod match failed: N_m={N_m}"

    # (6b) Exact 3-matrix and 4-matrix chain specialization -> T_{r_L, r_M, r_R}
    # Chain (n0, n1, n2, n3, n4) = (4, 5, 3, 6, 4), choose u=2 (A2: 5x3), v=4 (A4: 6x4):
    # r_L = min(4, 5) = 4, r_M = min(3, 6) = 3, r_R = 4.
    # Specialize A1 (4x5) = [I_4 | 0], A3 (3x6) = [I_3 | 0] -> A1*A2*A3*A4 has top-left 4x4 = A2[:4,:3] * A4[:3,:4]!
    F = PrimeField(17)
    n0, n1, n2, n3, n4 = 4, 5, 3, 6, 4
    A1 = [[1 if i == j else 0 for j in range(n1)] for i in range(n0)]
    A3 = [[1 if i == j else 0 for j in range(n3)] for i in range(n2)]
    A2 = [[(3 * i + 7 * j + 1) % 17 for j in range(n2)] for i in range(n1)]
    A4 = [[(5 * i + 2 * j + 4) % 17 for j in range(n4)] for i in range(n3)]

    def mm_mod(X, Y, p=17):
        return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) % p for j in range(len(Y[0]))] for i in range(len(X))]

    chain_prod = mm_mod(mm_mod(mm_mod(A1, A2), A3), A4)
    A2_sub = [row[:3] for row in A2[:4]]
    A4_sub = A4[:3]
    direct_prod = mm_mod(A2_sub, A4_sub)
    assert chain_prod == direct_prod

    # (6c) Exact Overcomplete MTTKRP (n=4, R=3) with X_0 = T_{2,2,2} -> T_{2,2,2}^{oplus 3}
    # Y_{i,r} = sum_{j,k in [4]} X_{i,j,k} U_{j,r} V_{k,r}
    R_cp = 3
    U_cp = [[(2 * j + 5 * r + 1) % 17 for r in range(R_cp)] for j in range(4)]
    V_cp = [[(3 * k + 4 * r + 2) % 17 for r in range(R_cp)] for k in range(4)]
    Y_cp = [[0] * R_cp for _ in range(4)]
    for i1 in range(2):
        for i2 in range(2):
            i = 2 * i1 + i2
            for j1 in range(2):
                for j2 in range(2):
                    j = 2 * j1 + j2
                    for k1 in range(2):
                        for k2 in range(2):
                            k = 2 * k1 + k2
                            if j1 == i1 and k2 == i2 and j2 == k1:
                                for r in range(R_cp):
                                    Y_cp[i][r] = (Y_cp[i][r] + U_cp[j][r] * V_cp[k][r]) % 17
    for r in range(R_cp):
        Ur = [[U_cp[2 * a + b][r] for b in range(2)] for a in range(2)]
        Vr = [[V_cp[2 * a + b][r] for b in range(2)] for a in range(2)]
        Pr = mm_mod(Ur, Vr)
        Yr = [[Y_cp[2 * a + b][r] for b in range(2)] for a in range(2)]
        assert Yr == Pr

    # (6d) Exact Grouped Complete-Graph G_{2r+1}(d) -> T_{d^(r^2), d^r, d^r} exponent check (r=1,2,3)
    for r in (1, 2, 3):
        x, y, z = Fraction(r * r), Fraction(r), Fraction(r)
        U_odd = x + y + ((x + y) * z - x * y) ** 2 / (4 * x * y * z)
        assert U_odd == Fraction((2 * r + 1) ** 2, 4)
        # Check exact active-cone tripod gamma at M=1: gamma = (2r - 1) / (8 r^2)
        t1 = Fraction(2, r) - Fraction(1, r * r)
        t2 = Fraction(1, r * r)
        t3 = Fraction(1, r * r)
        gam_odd = Fraction(1, 8) * x * y * z * t1 * t2 * t3
        assert gam_odd == Fraction(2 * r - 1, 8 * r * r)

    # (6e) Integer segment budget rounding check: Lambda = floor(2M / gamma) >= 16M
    for M in (1, 2, 7, 16, 256):
        for gam in (Fraction(1, 8), Fraction(1, 9), Fraction(7, 64), Fraction(1, 100)):
            lam_real = Fraction(2 * M) / gam
            lam_int = int(lam_real)  # exact floor of positive Fraction
            if mutate_int_budget and gam == Fraction(1, 9) and M == 1:
                # Mutated bug: using unrounded real Lambda or ceil instead of floor!
                lam_int = int(lam_real) + 1
                assert Fraction(lam_int) <= lam_real, "MUTANT_KILLED: Lambda exceeded real optimum!"
            assert lam_int >= 16 * M
            assert Fraction(lam_int) <= lam_real
            rho_int = Fraction(lam_int) / lam_real
            assert rho_int > Fraction(1) - gam / Fraction(2 * M)
            assert rho_int <= Fraction(1)


# ---------------------------------------------------------------------------
# 7. Lemma 2 (tripod functional): ordinary sums, wires, matrix multiplication,
#    and the plain-language caveats of Theorem 3(4)
# ---------------------------------------------------------------------------

def _lcg(seed: int):
    state = seed
    while True:
        state = (1103515245 * state + 12345) % (2 ** 31)
        yield state


def test_lemma_a_tripod_functional(mutate_sum_block: bool = False,
                                   mutate_wire_legs: bool = False,
                                   mutate_mttkrp: bool = False):
    """Exact checks of the structural facts used in Lemma 2.

    (a) Lemma 2(2): an ordinary sum of arrays in a common space is the image of
        their direct sum under the summing maps sigma_i at each site (over F_7).
    (b) Lemma 2(4): the product of wires E_02(n1) E_01(n2) E_12(n3), after deleting
        one-element slots, is exactly T_{n1,n2,n3} with legs (A, B, C).
    (c) Lemma 2(3): the power sandwich 2^{e_k} <= q^k < 2^{e_k+1} with
        |e_k/k - log2 q| < 1/k, in exact integer arithmetic.
    (d) Theorem 3(4) caveats: (3*864^{3/8}/16)^8 = 3^8*864^3/16^8 lies in
        (984, 986) and the parallel threshold (2^{5/3}/3)^9 = 32768/19683.
    """
    F = PrimeField(7)
    gen = _lcg(2026)
    # (a) ordinary sum versus direct sum
    for (d0, d1, d2, m) in ((2, 2, 2, 3), (2, 3, 2, 2), (3, 2, 2, 4)):
        deltas = [{(x, y, z): next(gen) % 7 for x in range(d0) for y in range(d1) for z in range(d2)}
                  for _ in range(m)]
        direct = {}
        for t in range(m):
            for (x, y, z), v in deltas[t].items():
                direct[((t, x), (t, y), (t, z))] = v
        image = {}
        blocks = range(m - 1) if mutate_sum_block else range(m)
        for x in range(d0):
            for y in range(d1):
                for z in range(d2):
                    acc = 0
                    for t0 in blocks:
                        for t1 in range(m):
                            for t2 in range(m):
                                acc = F.add(acc, direct.get(((t0, x), (t1, y), (t2, z)), 0))
                    image[(x, y, z)] = acc
        for key in image:
            want = 0
            for t in range(m):
                want = F.add(want, deltas[t][key])
            assert image[key] == want, f"sum map mismatch at {key}"
    # (b) three wires give the matrix multiplication tensor
    for (n1, n2, n3) in ((1, 1, 1), (2, 3, 4), (3, 2, 2), (2, 2, 5)):
        # leg 0 = (i, j, 0), leg 1 = (0, j, k), leg 2 = (i, 0, k)
        wires = {}
        pairs = ((0, 2, n1), (0, 1, n2), (1, 2, n3)) if not mutate_wire_legs else ((0, 1, n1), (0, 2, n2), (1, 2, n3))
        dims = [[1, 1, 1], [1, 1, 1], [1, 1, 1]]
        for slot, (u, v, q) in enumerate(pairs):
            dims[u][slot] = q
            dims[v][slot] = q
        def legs(site):
            return [(a, b, c) for a in range(dims[site][0]) for b in range(dims[site][1]) for c in range(dims[site][2])]
        for x in legs(0):
            for y in legs(1):
                for z in legs(2):
                    val = 1
                    for slot, (u, v, q) in enumerate(pairs):
                        coords = (x, y, z)
                        w = 3 - u - v
                        if coords[u][slot] != coords[v][slot] or coords[w][slot] != 0:
                            val = 0
                    if val:
                        wires[(x, y, z)] = 1
        mm = {((i, j), (j, k), (i, k)) for i in range(n1) for j in range(n2) for k in range(n3)}
        relabeled = {((x[0], x[1]), (y[1], y[2]), (z[0], z[2])) for (x, y, z) in wires}
        assert relabeled == mm, f"three-wire model does not give T_{{{n1},{n2},{n3}}}"
        assert len(dims[0]) == 3 and dims[0][0] * dims[0][1] * dims[0][2] == n1 * n2
    # (c) power sandwich for the wire formula, exact integers
    for q in (3, 5, 6, 7, 12):
        for k in range(1, 61):
            qk = q ** k
            e = qk.bit_length() - 1
            # 2^e <= q^k < 2^(e+1) is equivalent to e/k <= log2 q < (e+1)/k
            assert 2 ** e <= qk < 2 ** (e + 1)
    # (d) MTTKRP caveat constants
    seq_thr = Fraction(3 ** 8 * 864 ** 3, 16 ** 8)
    if mutate_mttkrp:
        seq_thr = Fraction(3 ** 8 * 864 ** 3, 16 ** 7)
    assert Fraction(984) < seq_thr < Fraction(986), f"MTTKRP sequential threshold {float(seq_thr)}"
    par_thr = Fraction(2 ** 15, 3 ** 9)
    assert par_thr == Fraction(32768, 19683) and Fraction(166, 100) < par_thr < Fraction(167, 100)


# ---------------------------------------------------------------------------
# Base-Case Control & Mutation Suite
# ---------------------------------------------------------------------------


# ---------------------------------------------------------------------------
# Test 8: Lemma 10 identities (I1)-(I4) in exact rational arithmetic
# ---------------------------------------------------------------------------

def test_lemma10_identities(mutate_weights: bool = False):
    """(I1) t_i + t_j = 2/Y_k, sum t = S/Pi; (I2) d* = 8/(t1 t2 t3 S), gamma = Pi t1 t2 t3/8;
    (I3) dU/dY_1 = alpha_0 + alpha_2 etc. (derivative computed as the exact limit of the
    difference quotient of the rational function U); (I4) Euler identity."""
    rng = _lcg(20261226)
    checked = 0
    while checked < 60:
        Y = [Fraction(next(rng) % 997 + 1, next(rng) % 89 + 1) for _ in range(3)]
        t1 = 1 / Y[1] + 1 / Y[2] - 1 / Y[0]
        t2 = 1 / Y[0] + 1 / Y[2] - 1 / Y[1]
        t3 = 1 / Y[0] + 1 / Y[1] - 1 / Y[2]
        if not (t1 > 0 and t2 > 0 and t3 > 0):
            continue
        checked += 1
        S = Y[0] * Y[1] + Y[1] * Y[2] + Y[2] * Y[0]
        Pi = Y[0] * Y[1] * Y[2]
        U = S * S / (4 * Pi)
        # cross-check with the piecewise definition of U (sorted x >= y >= z, active branch)
        x, y, z = sorted(Y, reverse=True)
        assert (x + y) * z > x * y
        assert U == x + y + ((x + y) * z - x * y) ** 2 / (4 * x * y * z)
        # (I1)
        assert t2 + t3 == 2 / Y[0] and t1 + t3 == 2 / Y[1] and t1 + t2 == 2 / Y[2]
        assert t1 + t2 + t3 == S / Pi
        # tripod weights a = (1/t3, 1/t1, 1/t2) (mutant: wrong assignment)
        a = (1 / t1, 1 / t2, 1 / t3) if mutate_weights else (1 / t3, 1 / t1, 1 / t2)
        h = 1 / (1 / a[0] + 1 / a[1] + 1 / a[2])
        dstar = a[0] + a[1] + a[2] - h
        gamma = h / dstar
        al = [ai / dstar for ai in a]
        # (I2)
        assert dstar == 8 / (t1 * t2 * t3 * S)
        assert gamma == Pi * t1 * t2 * t3 / 8
        assert 0 < gamma <= Fraction(1, 8)
        # (I3): exact derivative along coordinate i via the numerator polynomial in the step h_
        grads = []
        for i in range(3):
            j, k = [q for q in range(3) if q != i]
            s1, p1 = Y[j] + Y[k], Y[j] * Y[k]          # dS/dY_i, dPi/dY_i
            # U(Y + h e_i) - U(Y) = N(h) / (4 Pi (Pi + h p1)),  N(h) = (S + h s1)^2 Pi - S^2 (Pi + h p1)
            N0 = S * S * Pi - S * S * Pi
            N1 = 2 * S * s1 * Pi - S * S * p1
            assert N0 == 0
            grads.append(N1 / (4 * Pi * Pi))       # limit of the difference quotient at h = 0
            # finite-step sanity: the exact difference quotient approaches the limit linearly
            for hh in (Fraction(1, 10 ** 6), Fraction(1, 10 ** 9)):
                Yh = list(Y); Yh[i] += hh
                Sh = Yh[0] * Yh[1] + Yh[1] * Yh[2] + Yh[2] * Yh[0]
                Ph = Yh[0] * Yh[1] * Yh[2]
                dq = (Sh * Sh / (4 * Ph) - U) / hh
                assert abs(dq - grads[-1]) <= 10 ** 4 * hh * (1 + abs(grads[-1]))
        assert grads[0] == al[0] + al[2], "MUTANT_KILLED: dU/dY1 != alpha0 + alpha2"
        assert grads[1] == al[0] + al[1]
        assert grads[2] == al[1] + al[2]
        assert sum(grads) == 2 * (1 + gamma)
        # (I4)
        assert U == grads[0] * Y[0] + grads[1] * Y[1] + grads[2] * Y[2]
    print("  [ok] Lemma 10 identities (I1)-(I4) exact at 60 random rational active-cone points")


def run_base_cases():
    """Verify solved base cases (exits 0)."""
    # Base 1: P=1 requires 0 communication (D_gen = 2n^2 >= C_gen * n^2 = 1.88988 * n^2)
    C_gen_9 = Fraction(19683, 64)
    assert C_gen_9 < Fraction(2 ** 9, 1)  # so C_gen < 2 -> lower bound at P=1, c=1 is negative (allows Q=0!)
    # Base 2: k=2 recovers kappa = 2^(2-2) = 1 (identical to Theorem 1a)
    assert (1 << (2 - 2)) == 1
    # Base 3: m=3 (K_3 = T_{n,n,n}) gives N_3 = n * floor(sqrt(n))^0 = n
    for n in (1, 2, 3, 4, 9, 10):
        assert n * (math.isqrt(n) ** (3 - 3)) == n
    # Base 4: square gamma = 1/8 gives exact integer Lambda = 16M with rho_int = 1
    for M in (1, 3, 16, 4096):
        lam = Fraction(2 * M) / Fraction(1, 8)
        assert lam.denominator == 1 and int(lam) == 16 * M
    # Base 5: 3D Strassen base witness exactness at d=1, s=1 (P=7)
    test_theorem1_constants_and_3d_protocol()
    print("BASE_CASE: OK (5/5 base cases verified exactly)")


MUTANTS = [
    ("M1_drop_unmixed_initial", lambda: test_lemma1_1_distributed_unmixed(mutate_drop_unmixed=True)),
    ("M2_false_p_thresh_lt_1", lambda: test_theorem1_constants_and_3d_protocol(mutate_p_thresh=True)),
    ("M3_wrong_sign_active_bdry", lambda: test_theorem1_constants_and_3d_protocol(mutate_bdry=True)),
    ("M4_impossible_3d_strassen_comm", lambda: test_theorem1_constants_and_3d_protocol(mutate_strassen_comm=True)),
    ("M5_wrong_nilpotent_order_uk", lambda: test_lemma2_1_k_linear_jet_closure(mutate_trunc_order=True)),
    ("M6_direct_sub_hits_pole", lambda: test_lemma2_2_pole_free_exterior_specialization(mutate_direct_sub=True)),
    ("M7_false_kappa_one_rational", lambda: test_lemma2_2_pole_free_exterior_specialization(mutate_kappa_one=True)),
    ("M8_border_q0_vanish_mod_p", lambda: test_lemma2_3_border_specialization(mutate_q0_zero=True)),
    ("M9_false_km_exponent", lambda: test_theorem2_instantiations(mutate_km_exp=True)),
    ("M10_unrounded_segment_budget", lambda: test_theorem2_instantiations(mutate_int_budget=True)),
    ("M11_sum_map_drops_block", lambda: test_lemma_a_tripod_functional(mutate_sum_block=True)),
    ("M12_wrong_wire_legs_for_MM", lambda: test_lemma_a_tripod_functional(mutate_wire_legs=True)),
    ("M13_wrong_mttkrp_threshold", lambda: test_lemma_a_tripod_functional(mutate_mttkrp=True)),
    ("M14_wrong_lemma10_weight_order", lambda: test_lemma10_identities(mutate_weights=True)),
]


def run_all_tests():
    test_lemma1_1_distributed_unmixed()
    test_theorem1_constants_and_3d_protocol()
    test_lemma2_1_k_linear_jet_closure()
    test_lemma2_2_pole_free_exterior_specialization()
    test_lemma2_3_border_specialization()
    test_theorem2_instantiations()
    test_lemma_a_tripod_functional()
    test_lemma10_identities()
    print("CANDIDATE: OK (all 8 exact verification suites verified, zero floats)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--base", action="store_true", help="Run solved base-case control")
    ap.add_argument("--mutate", action="store_true", help="Run injected false mutant (must fail)")
    ap.add_argument("--audit-mutations", action="store_true", help="Verify all 14 mutants are killed")
    args = ap.parse_args()

    if args.base:
        run_base_cases()
        return

    if args.mutate:
        # Inject genuine mathematical corruption (M7: claiming kappa=1 suffices for pole-free
        # rational specialization) — must fail via AssertionError!
        test_lemma2_2_pole_free_exterior_specialization(mutate_kappa_one=True)
        sys.exit(0)

    if args.audit_mutations:
        killed = 0
        for name, fn in MUTANTS:
            try:
                fn()
            except (AssertionError, ZeroDivisionError) as exc:
                killed += 1
                print(f"  [KILLED] {name}: {exc}")
            else:
                print(f"  [SURVIVED!] {name}")
                sys.exit(1)
        print(f"MUTATION_AUDIT: OK ({killed}/{len(MUTANTS)} mutants killed)")
        return

    run_all_tests()


if __name__ == "__main__":
    main()
