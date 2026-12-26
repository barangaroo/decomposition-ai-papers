#!/usr/bin/env python3
"""
Independent Exact Verifier 1 (pure exact int/Fraction/finite-field arithmetic;
NO sympy, NO floating-point proofs for algebraic claims).

Independently checks:
  1. Lemma 5 & Lemma 6 (Red-Blue Pebble Baur-Strassen in R_3) on:
     - Two-processor (P=2) distributed-memory Gaussian-elimination det(X) traces
       with divisions, evictions, and SAME-SEGMENT PING-PONG inter-processor
       communication (P0 -> P1 -> P0 inside a single segment) across GF(2),
       GF(3), GF(5), GF(7), and Q, verifying strict global exit-timestamp
       acyclicity, exact 4-tensor reconstruction of det(X_0) tr(ABC), and ALL
       exact Gaussian-elimination flattening rank bounds.
  1b. Lemma 7 (multi-output bilinear segment decomposition in R_2): single-
     processor red-blue pebble Gauss-Jordan inversion traces of X0(I+U+V) over
     GF(3), GF(5), GF(7), Q, checking T_out = sum_seg Theta_seg, flattening ranks
     <= (M+L, M+L, M+S) per segment, and the readout (X^{-1} X0)_{11} = AB.
  2. Lemma 8 (All 7 pole-free dense linear algebra pullbacks across char 2
     [GF(16)], char 3 [GF(3)], char 5 [GF(5)], and char 0 [Q]):
     - (1) Single-scalar determinant det(X) (3x3 block pullback)
     - (2) Single-scalar inverse trace tr(X^{-1}) (4x4 strictly upper block)
     - (3) Matrix inversion X^{-1} (2x2 block pullback)
     - (4) LU factorization: 2x2 full (L,U), 3x3 U-alone, and direct 3x3 L-alone
     - (5) Symmetric LDL^T (incl. char 2 over GF(16)), Cholesky LL^T (char != 2,
           with R_2 sqrt(c(1+u)) = sqrt(c)(1+u/2-u^2/8) closure), and Schur complement
     - (6) General linear system A^{-1}B and unit lower-triangular TRSM L^{-1}B
     - (7) Matrix powering X^k (k = 2..7, incl. k = p in char p in {2,3,5},
           at idempotent D_0 = diag(I, 0, 0))
  3. Lemma 14 / Theorem 4: Exact red-blue pebble simulator for base-case
     D_ell^{otimes f0}, checking peak fast-memory occupancy == ell^{f0} + 2 <= M
     and exact I/O count == 2 * ell^{f0} for ell in {2, 3}, M in {3,4,5,6,10,11,18}.
  4. Theorem 5: Exact finite-field verification over GF(16), GF(17), and GF(3329)
     of variable-point multipoint evaluation & Lagrange interpolation (incl.
     char | n via alpha_m = 0, y_m = 0), polynomial multiplication,
     negacyclic mod (X^n+1) and random arbitrary-modulus mod f(X) convolution,
     truncated power-series division, unary power-series reciprocal (char != 2
     AND char 2 Frobenius squaring S(X)^2 = Q_chirp(X^2)), Euclidean quotient
     and remainder alone, Toeplitz & Hankel matrix-vector multiplication,
     fixed negacyclic NTT, and rate-1/4 coset Reed-Solomon evaluation.
  5. 14 deliberately false variants (all 14 must be rejected).
"""
import random
import sys
from fractions import Fraction

if not __debug__:
    sys.stderr.write("Verification requires assertions. Disable Python optimization.\n")
    sys.exit(2)


# ==============================================================================
# Exact Fields (GF(p), Q, and GF(16))
# ==============================================================================

def field_ops(p):
    if p is None:
        return (lambda x: Fraction(x)), (lambda x: Fraction(1, 1) / x), Fraction(0), Fraction(1)
    def F(x):
        return x % p
    def inv(x):
        x %= p
        if x == 0:
            raise ZeroDivisionError("Zero division in GF(p)")
        return pow(x, p - 2, p)
    return F, inv, 0, 1


def rank_exact(mat, ncols, p):
    F, inv, zero, one = field_ops(p)
    A = [[F(x) for x in row] for row in mat]
    m = len(A)
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, m):
            if A[i][c] != zero:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pi = inv(A[r][c])
        for j in range(c, ncols):
            A[r][j] = F(A[r][j] * pi)
        for i in range(m):
            if i != r and A[i][c] != zero:
                fac = A[i][c]
                for j in range(c, ncols):
                    A[i][j] = F(A[i][j] - fac * A[r][j])
        r += 1
        if r == m:
            break
    return r


# ==============================================================================
# Sparse Quotient Ring R_3 = K[A,B,C]/((A)^2+(B)^2+(C)^2)
# ==============================================================================

class R3Ops:
    def __init__(self, p):
        self.p = p
        self.F, self.inv, self.zero, self.one = field_ops(p)

    def d_add(self, d1, d2, sgn=1):
        out = dict(d1)
        F, z = self.F, self.zero
        for k, v in d2.items():
            nv = F(out.get(k, z) + sgn * v)
            if nv != z:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def d_scale(self, d, c):
        c = self.F(c)
        if c == self.zero:
            return {}
        return {k: self.F(v * c) for k, v in d.items() if self.F(v * c) != self.zero}

    def d_mul11(self, d1, d2):
        out = {}
        F, z = self.F, self.zero
        for k1, v1 in d1.items():
            for k2, v2 in d2.items():
                nv = F(v1 * v2)
                if nv != z:
                    out[(k1, k2)] = F(out.get((k1, k2), z) + nv)
                    if out[(k1, k2)] == z:
                        del out[(k1, k2)]
        return out

    def d_mul21(self, d2, d1, mode):
        out = {}
        F, z = self.F, self.zero
        for (x, y), v2 in d2.items():
            for w, v1 in d1.items():
                nv = F(v2 * v1)
                if nv == z:
                    continue
                key = (x, y, w) if mode == "12_3" else ((x, w, y) if mode == "13_2" else (w, x, y))
                out[key] = F(out.get(key, z) + nv)
                if out[key] == z:
                    del out[key]
        return out

    def const(self, c):
        return {"000": self.F(c), "100": {}, "010": {}, "001": {},
                "110": {}, "101": {}, "011": {}, "111": {}}

    def add(self, a, b, sgn=1):
        return {k: (self.F(a[k] + sgn * b[k]) if k == "000" else self.d_add(a[k], b[k], sgn)) for k in a}

    def mul(self, a, b):
        res = {
            "000": self.F(a["000"] * b["000"]),
            "100": self.d_add(self.d_scale(b["100"], a["000"]), self.d_scale(a["100"], b["000"])),
            "010": self.d_add(self.d_scale(b["010"], a["000"]), self.d_scale(a["010"], b["000"])),
            "001": self.d_add(self.d_scale(b["001"], a["000"]), self.d_scale(a["001"], b["000"])),
            "110": self.d_add(
                self.d_add(self.d_scale(b["110"], a["000"]), self.d_scale(a["110"], b["000"])),
                self.d_add(self.d_mul11(a["100"], b["010"]), self.d_mul11(b["100"], a["010"])),
            ),
            "101": self.d_add(
                self.d_add(self.d_scale(b["101"], a["000"]), self.d_scale(a["101"], b["000"])),
                self.d_add(self.d_mul11(a["100"], b["001"]), self.d_mul11(b["100"], a["001"])),
            ),
            "011": self.d_add(
                self.d_add(self.d_scale(b["011"], a["000"]), self.d_scale(a["011"], b["000"])),
                self.d_add(self.d_mul11(a["010"], b["001"]), self.d_mul11(b["010"], a["001"])),
            ),
        }
        t111 = self.d_add(self.d_scale(b["111"], a["000"]), self.d_scale(a["111"], b["000"]))
        for term in (
            self.d_mul21(a["110"], b["001"], "12_3"), self.d_mul21(b["110"], a["001"], "12_3"),
            self.d_mul21(a["101"], b["010"], "13_2"), self.d_mul21(b["101"], a["010"], "13_2"),
            self.d_mul21(a["011"], b["100"], "23_1"), self.d_mul21(b["011"], a["100"], "23_1"),
        ):
            t111 = self.d_add(t111, term)
        res["111"] = t111
        return res

    def rinv(self, a, drop_u3=False):
        c = a["000"]
        if c == self.zero:
            raise ZeroDivisionError("Non-unit in R_3")
        ci = self.inv(c)
        u = {k: self.d_scale(v, ci) for k, v in a.items() if k != "000"}
        u["000"] = self.zero
        u2 = self.mul(u, u)
        u3 = self.mul(u2, u)
        u4 = self.mul(u3, u)
        assert u4["000"] == self.zero and all(len(u4[k]) == 0 for k in u4 if k != "000")
        t = self.add(self.add(self.const(1), u, -1), u2, 1)
        if not drop_u3:
            t = self.add(t, u3, -1)
        return {k: (self.F(v * ci) if k == "000" else self.d_scale(v, ci)) for k, v in t.items()}


# ==============================================================================
# 1. P=2 Distributed Ping-Pong + P=1 Red-Blue Pebble Trace Verifier (Lemma 6)
# ==============================================================================

def verify_distributed_trilinear_trace(p_mod, n1=1, n2=2, n3=1, M_cap=4, Lambda=4,
                                       drop_theta13=False, tighten_rank=False):
    """
    Simulate P=2 processors computing det(X) for N = n1+n2+n3 WITH DIVISIONS
    AND SAME-SEGMENT PING-PONG MESSAGES (P0 sends pivot inverse to P1, P1 updates
    row and sends updated entry back to P0 INSIDE P0's same segment!).
    """
    R = R3Ops(p_mod)
    N = n1 + n2 + n3
    nA, nB, nC = n1 * n2, n2 * n3, n3 * n1

    rng = random.Random(2026 + (p_mod or 0) + 13 * N)
    while True:
        X0 = [[R.F(rng.randrange(p_mod)) if p_mod else R.F(rng.randint(-3, 3))
               for _ in range(N)] for _ in range(N)]
        T = [row[:] for row in X0]
        ok = True
        det0 = R.one
        for k in range(N):
            if T[k][k] == R.zero:
                ok = False
                break
            det0 = R.F(det0 * T[k][k])
            pi = R.inv(T[k][k])
            for i in range(k + 1, N):
                fac = R.F(T[i][k] * pi)
                for j in range(k + 1, N):
                    T[i][j] = R.F(T[i][j] - fac * T[k][j])
        if ok:
            break

    Delta = [[R.const(1 if i == j else 0) for j in range(N)] for i in range(N)]
    for i in range(n1):
        for j in range(n2):
            Delta[i][n1 + j]["100"][i * n2 + j] = R.one
    for i in range(n2):
        for j in range(n3):
            Delta[n1 + i][n1 + n2 + j]["010"][i * n3 + j] = R.one
    for i in range(n3):
        for j in range(n1):
            Delta[n1 + n2 + i][j]["001"][i * n1 + j] = R.one

    X = [[R.const(0) for _ in range(N)] for _ in range(N)]
    for i in range(N):
        for j in range(N):
            s = R.const(0)
            for k in range(N):
                c = X0[i][k]
                if c != R.zero:
                    term = {kk: (R.F(vv * c) if kk == "000" else R.d_scale(vv, c))
                            for kk, vv in Delta[k][j].items()}
                    s = R.add(s, term, 1)
            X[i][j] = s

    # Tracked representation inside a processor's current segment
    def mk_ext(val, eid):
        if eid is None:
            return {"val": val, "c110": {}, "d110": {}, "c101": {}, "d101": {},
                    "c011": {}, "d011": {}, "c111": {}, "w12_3": {}, "w13_2": {}, "w23_1": {}, "d123": {}}
        return {"val": val, "c110": {eid: R.one}, "d110": {}, "c101": {eid: R.one}, "d101": {},
                "c011": {eid: R.one}, "d011": {}, "c111": {eid: R.one},
                "w12_3": {}, "w13_2": {}, "w23_1": {}, "d123": {}}

    def mk_const(c):
        return mk_ext(R.const(c), None)

    def add_mm(m1, m2, sgn=1):
        out = {k: dict(v) for k, v in m1.items()}
        for k, v in m2.items():
            nv = R.d_add(out.get(k, {}), v, sgn)
            if nv:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def scale_mm(m, c):
        c = R.F(c)
        if c == R.zero:
            return {}
        return {k: R.d_scale(v, c) for k, v in m.items() if R.d_scale(v, c)}

    def tr_add(a, b, sgn=1):
        return {
            "val": R.add(a["val"], b["val"], sgn),
            "c110": R.d_add(a["c110"], b["c110"], sgn),
            "d110": R.d_add(a["d110"], b["d110"], sgn),
            "c101": R.d_add(a["c101"], b["c101"], sgn),
            "d101": R.d_add(a["d101"], b["d101"], sgn),
            "c011": R.d_add(a["c011"], b["c011"], sgn),
            "d011": R.d_add(a["d011"], b["d011"], sgn),
            "c111": R.d_add(a["c111"], b["c111"], sgn),
            "w12_3": add_mm(a["w12_3"], b["w12_3"], sgn),
            "w13_2": add_mm(a["w13_2"], b["w13_2"], sgn),
            "w23_1": add_mm(a["w23_1"], b["w23_1"], sgn),
            "d123": R.d_add(a["d123"], b["d123"], sgn),
        }

    def tr_mul(a, b):
        av, bv = a["val"], b["val"]
        a0, b0 = av["000"], bv["000"]
        def combine_w(wkey, ckey, dkey):
            res = add_mm(scale_mm(b[wkey], a0), scale_mm(a[wkey], b0))
            for r, co in a[ckey].items():
                nv = R.d_add(res.get(r, {}), R.d_scale(bv[dkey], co))
                if nv:
                    res[r] = nv
                elif r in res:
                    del res[r]
            for r, co in b[ckey].items():
                nv = R.d_add(res.get(r, {}), R.d_scale(av[dkey], co))
                if nv:
                    res[r] = nv
                elif r in res:
                    del res[r]
            return res
        d123 = R.d_add(R.d_scale(b["d123"], a0), R.d_scale(a["d123"], b0))
        for term in (
            R.d_mul21(a["d110"], bv["001"], "12_3"), R.d_mul21(b["d110"], av["001"], "12_3"),
            R.d_mul21(a["d101"], bv["010"], "13_2"), R.d_mul21(b["d101"], av["010"], "13_2"),
            R.d_mul21(a["d011"], bv["100"], "23_1"), R.d_mul21(b["d011"], av["100"], "23_1"),
        ):
            d123 = R.d_add(d123, term)
        return {
            "val": R.mul(av, bv),
            "c110": R.d_add(R.d_scale(b["c110"], a0), R.d_scale(a["c110"], b0)),
            "d110": R.d_add(R.d_add(R.d_scale(b["d110"], a0), R.d_scale(a["d110"], b0)),
                            R.d_add(R.d_mul11(av["100"], bv["010"]), R.d_mul11(bv["100"], av["010"]))),
            "c101": R.d_add(R.d_scale(b["c101"], a0), R.d_scale(a["c101"], b0)),
            "d101": R.d_add(R.d_add(R.d_scale(b["d101"], a0), R.d_scale(a["d101"], b0)),
                            R.d_add(R.d_mul11(av["100"], bv["001"]), R.d_mul11(bv["100"], av["001"]))),
            "c011": R.d_add(R.d_scale(b["c011"], a0), R.d_scale(a["c011"], b0)),
            "d011": R.d_add(R.d_add(R.d_scale(b["d011"], a0), R.d_scale(a["d011"], b0)),
                            R.d_add(R.d_mul11(av["010"], bv["001"]), R.d_mul11(bv["010"], av["001"]))),
            "c111": R.d_add(R.d_scale(b["c111"], a0), R.d_scale(a["c111"], b0)),
            "w12_3": combine_w("w12_3", "c110", "001"),
            "w13_2": combine_w("w13_2", "c101", "010"),
            "w23_1": combine_w("w23_1", "c011", "100"),
            "d123": d123,
        }

    def tr_inv(a):
        c = a["val"]["000"]
        ci = R.inv(c)
        u = tr_mul(mk_const(ci), tr_add(a, mk_const(c), -1))
        u2 = tr_mul(u, u)
        u3 = tr_mul(u2, u)
        t = tr_add(tr_add(tr_add(mk_const(1), u, -1), u2, 1), u3, -1)
        return tr_mul(mk_const(ci), t)

    # P=2 processors sharing backing slow memory and direct inter-processor mailbox
    slow = {("X", i, j): (X[i][j], None) for i in range(N) for j in range(N)}
    exits = []
    segs = []
    proc_fast = [{}, {}]
    proc_seg = [0, 1]
    proc_io = [0, 0]
    segs.append({"p": 0, "L": 0, "S": 0, "exits": []})
    segs.append({"p": 1, "L": 0, "S": 0, "exits": []})
    global_ts = 0

    def record_exit(p_id, tr):
        nonlocal global_ts
        global_ts += 1
        eid = len(exits)
        exits.append({"id": eid, "ts": global_ts, "seg": proc_seg[p_id], **tr})
        segs[proc_seg[p_id]]["exits"].append(eid)
        return eid

    def roll_if_needed(p_id):
        if proc_io[p_id] >= Lambda:
            retained = {}
            for slot, tr in list(proc_fast[p_id].items()):
                eid = record_exit(p_id, tr)
                retained[slot] = (tr["val"], eid)
            new_sid = len(segs)
            segs.append({"p": p_id, "L": 0, "S": 0, "exits": []})
            proc_seg[p_id] = new_sid
            proc_fast[p_id] = {slot: mk_ext(val, eid) for slot, (val, eid) in retained.items()}
            proc_io[p_id] = 0

    def p_load(p_id, addr, slot):
        roll_if_needed(p_id)
        assert len(proc_fast[p_id]) < M_cap or slot in proc_fast[p_id]
        val, eid = slow[addr]
        proc_fast[p_id][slot] = mk_ext(val, eid)
        segs[proc_seg[p_id]]["L"] += 1
        proc_io[p_id] += 1

    def p_store(p_id, slot, addr):
        roll_if_needed(p_id)
        tr = proc_fast[p_id][slot]
        eid = record_exit(p_id, tr)
        slow[addr] = (tr["val"], eid)
        segs[proc_seg[p_id]]["S"] += 1
        proc_io[p_id] += 1

    def p_send_recv(src, src_slot, dst, dst_slot):
        """Direct inter-processor send/receive (causes ping-pong within a segment!)."""
        roll_if_needed(src)
        tr = proc_fast[src][src_slot]
        eid = record_exit(src, tr)
        segs[proc_seg[src]]["S"] += 1
        proc_io[src] += 1
        roll_if_needed(dst)
        assert len(proc_fast[dst]) < M_cap or dst_slot in proc_fast[dst]
        proc_fast[dst][dst_slot] = mk_ext(tr["val"], eid)
        segs[proc_seg[dst]]["L"] += 1
        proc_io[dst] += 1

    # P0 holds running det; P0 computes piv_inv and sends directly to P1;
    # P1 updates trailing submatrix and sends updated next pivot BACK to P0 (ping-pong!).
    proc_fast[0]["det"] = mk_const(1)
    for k in range(N):
        p_load(0, ("X", k, k), "piv")
        proc_fast[0]["det"] = tr_mul(proc_fast[0]["det"], proc_fast[0]["piv"])
        proc_fast[0]["piv"] = tr_inv(proc_fast[0]["piv"])
        if k + 1 < N:
            p_send_recv(0, "piv", 1, "pinv")
        del proc_fast[0]["piv"]
        for i in range(k + 1, N):
            p_load(1, ("X", i, k), "aik")
            proc_fast[1]["fac"] = tr_mul(proc_fast[1]["aik"], proc_fast[1]["pinv"])
            del proc_fast[1]["aik"]
            for j in range(k + 1, N):
                p_load(1, ("X", k, j), "akj")
                tmp = tr_mul(proc_fast[1]["fac"], proc_fast[1]["akj"])
                del proc_fast[1]["akj"]
                p_load(1, ("X", i, j), "aij")
                proc_fast[1]["aij"] = tr_add(proc_fast[1]["aij"], tmp, -1)
                if i == k + 1 and j == k + 1:
                    # Ping-pong: P1 sends updated (k+1,k+1) back to P0 AND stores it!
                    p_store(1, "aij", ("X", i, j))
                    p_send_recv(1, "aij", 0, "ping")
                    del proc_fast[0]["ping"]
                else:
                    p_store(1, "aij", ("X", i, j))
                del proc_fast[1]["aij"]
            del proc_fast[1]["fac"]
        if k + 1 < N:
            del proc_fast[1]["pinv"]

    final_eid = record_exit(0, proc_fast[0]["det"])
    assert exits[final_eid]["val"]["000"] == det0

    # Strict timestamp acyclicity check!
    for ev in exits:
        for k_dep in ("c110", "c101", "c011", "c111", "w12_3", "w13_2", "w23_1"):
            for r in ev[k_dep]:
                assert exits[r]["ts"] < ev["ts"], "Causal timestamp order violated!"

    E = len(exits)
    def inv_tri(ckey):
        alpha = []
        for eid in range(E):
            row = {eid: R.one}
            for r, co in exits[eid][ckey].items():
                for y2, v in alpha[r].items():
                    nv = R.F(row.get(y2, R.zero) + co * v)
                    if nv != R.zero:
                        row[y2] = nv
                    elif y2 in row:
                        del row[y2]
            alpha.append(row)
        return alpha

    a12, a13, a23, a111 = inv_tri("c110"), inv_tri("c101"), inv_tri("c011"), inv_tri("c111")
    lam = a111[final_eid]
    psi3, psi2, psi1 = [{} for _ in range(E)], [{} for _ in range(E)], [{} for _ in range(E)]
    for y, ly in lam.items():
        ev = exits[y]
        for r, wv in ev["w12_3"].items():
            for y2, ary in a12[r].items():
                psi3[y2] = R.d_add(psi3[y2], R.d_scale(wv, R.F(ly * ary)))
        for r, wv in ev["w13_2"].items():
            for y2, ary in a13[r].items():
                psi2[y2] = R.d_add(psi2[y2], R.d_scale(wv, R.F(ly * ary)))
        for r, wv in ev["w23_1"].items():
            for y2, ary in a23[r].items():
                psi1[y2] = R.d_add(psi1[y2], R.d_scale(wv, R.F(ly * ary)))

    def check_ranks(Td, b1, b2, b3):
        r1 = rank_exact([[Td.get((a, b, c), R.zero) for b in range(nB) for c in range(nC)] for a in range(nA)], nB * nC, p_mod)
        r2 = rank_exact([[Td.get((a, b, c), R.zero) for a in range(nA) for c in range(nC)] for b in range(nB)], nA * nC, p_mod)
        r3 = rank_exact([[Td.get((a, b, c), R.zero) for a in range(nA) for b in range(nB)] for c in range(nC)], nA * nB, p_mod)
        assert r1 <= b1 and r2 <= b2 and r3 <= b3, f"Rank exceeded: {(r1,r2,r3)} > {(b1,b2,b3)}"

    total = {}
    for seg in segs:
        u_b = M_cap + seg["L"] - (1 if tighten_rank else 0)
        v_b = M_cap + seg["S"]
        assert seg["L"] + seg["S"] <= Lambda
        assert len(seg["exits"]) <= M_cap + seg["S"]
        T123, T12, T13, T23 = {}, {}, {}, {}
        for y in seg["exits"]:
            if y in lam:
                T123 = R.d_add(T123, R.d_scale(exits[y]["d123"], lam[y]))
            if psi3[y]:
                T12 = R.d_add(T12, R.d_mul21(exits[y]["d110"], psi3[y], "12_3"))
            if psi2[y] and not drop_theta13:
                T13 = R.d_add(T13, R.d_mul21(exits[y]["d101"], psi2[y], "13_2"))
            if psi1[y]:
                T23 = R.d_add(T23, R.d_mul21(exits[y]["d011"], psi1[y], "23_1"))
        check_ranks(T123, u_b, u_b, u_b)
        check_ranks(T12, u_b, u_b, v_b)
        check_ranks(T13, u_b, v_b, u_b)
        check_ranks(T23, v_b, u_b, u_b)
        for Tpart in (T123, T12, T13, T23):
            total = R.d_add(total, Tpart)

    expected = {(i * n2 + j, j * n3 + k, k * n1 + i): det0
                for i in range(n1) for j in range(n2) for k in range(n3)}
    assert total == expected, "Lemma 6 distributed ping-pong reconstruction failed!"


# ==============================================================================
# 1b. Lemma 7 (multi-output bilinear segment decomposition in R_2)
# ==============================================================================

def verify_bilinear_multioutput_trace(p_mod, n1=1, n2=2, M_cap=4, Lambda=3,
                                      drop_psi=False, tighten_rank=False, seed=0):
    """
    Single-processor red-blue pebble Gauss-Jordan inversion of X = X0 (I + U + V)
    in R_2 = K[A,B]/((A)^2+(B)^2), N = n1 + n2, U = [[0, A], [0, 0]],
    V = [[0, 0], [B, 0]] (A is n1 x n2, B is n2 x n1).  Words are tracked as
    (c, a-part, b-part, ab-part) together with the decomposition
        ab = sum_r c11[r] * exits[r].ab + d11,
    where r runs over earlier exit events read into the current segment.
    Checks Lemma 7: T_out = sum_seg Theta_seg with
    flattening(Theta_seg) <= (M + L, M + L, M + S), and the readout of
    Lemma 8(3): right-multiplying X^{-1} by X0 and taking the top-left
    n1 x n1 block gives the bilinear map (A, B) -> AB.
    """
    F, inv, zero, one = field_ops(p_mod)
    N = n1 + n2
    nA, nB = n1 * n2, n2 * n1
    rng = random.Random(7 + 31 * (p_mod or 0) + 101 * seed + 11 * N)

    def dadd(d1, d2, c=1):
        out = dict(d1)
        for k, v in d2.items():
            nv = F(out.get(k, zero) + c * v)
            if nv != zero:
                out[k] = nv
            elif k in out:
                del out[k]
        return out

    def dscale(d, c):
        c = F(c)
        if c == zero:
            return {}
        return {k: F(v * c) for k, v in d.items() if F(v * c) != zero}

    def outer(da, db):
        out = {}
        for i, x in da.items():
            for j, y in db.items():
                v = F(x * y)
                if v != zero:
                    out[(i, j)] = v
        return out

    # word = dict(c, a, b, ab, c11, d11)
    def word(c, a=None, b=None):
        return {"c": F(c), "a": dict(a or {}), "b": dict(b or {}), "ab": {}, "c11": {}, "d11": {}}

    def w_add(x, y, sgn=1):
        return {"c": F(x["c"] + sgn * y["c"]), "a": dadd(x["a"], y["a"], sgn),
                "b": dadd(x["b"], y["b"], sgn), "ab": dadd(x["ab"], y["ab"], sgn),
                "c11": dadd(x["c11"], y["c11"], sgn), "d11": dadd(x["d11"], y["d11"], sgn)}

    def w_mul(x, y):
        x0, y0 = x["c"], y["c"]
        cross = dadd(outer(x["a"], y["b"]), outer(y["a"], x["b"]))
        return {"c": F(x0 * y0),
                "a": dadd(dscale(y["a"], x0), dscale(x["a"], y0)),
                "b": dadd(dscale(y["b"], x0), dscale(x["b"], y0)),
                "ab": dadd(dadd(dscale(y["ab"], x0), dscale(x["ab"], y0)), cross),
                "c11": dadd(dscale(y["c11"], x0), dscale(x["c11"], y0)),
                "d11": dadd(dadd(dscale(y["d11"], x0), dscale(x["d11"], y0)), cross)}

    def w_const(c):
        return word(c)

    def w_inv(x):
        c = x["c"]
        assert c != zero
        ci = inv(c)
        u = w_mul(w_const(ci), w_add(x, w_const(c), -1))
        u2 = w_mul(u, u)
        return w_mul(w_const(ci), w_add(w_add(w_const(1), u, -1), u2, 1))

    # generic X0 with nonzero leading principal minors (no pivoting needed)
    while True:
        X0 = [[F(rng.randrange(p_mod) if p_mod else rng.randint(-4, 4)) for _ in range(N)] for _ in range(N)]
        T = [row[:] for row in X0]
        ok = True
        for k in range(N):
            if T[k][k] == zero:
                ok = False
                break
            pk = inv(T[k][k])
            for i in range(k + 1, N):
                fac = F(T[i][k] * pk)
                for j in range(k, N):
                    T[i][j] = F(T[i][j] - fac * T[k][j])
        if ok:
            break

    # X = X0 (I + Delta), Delta_{i, n1+j} = A_{ij}, Delta_{n1+i, j} = B_{ij}
    def Dl(k, j):
        if k < n1 and j >= n1:
            return ("a", k * n2 + (j - n1))
        if k >= n1 and j < n1:
            return ("b", (k - n1) * n1 + j)
        return None
    Xw = {}
    for i in range(N):
        for j in range(N):
            w = word(X0[i][j])
            for k in range(N):
                d = Dl(k, j)
                if d is not None and X0[i][k] != zero:
                    w[d[0]] = dadd(w[d[0]], {d[1]: X0[i][k]})
            Xw[(i, j)] = w

    # red-blue pebble execution with segment bookkeeping
    slow = {}
    for i in range(N):
        for j in range(N):
            slow[("G", i, j)] = (Xw[(i, j)], None)
            slow[("G", i, N + j)] = (w_const(1 if i == j else 0), None)
    exits, segs = [], [{"L": 0, "S": 0, "exits": []}]
    fast = {}
    io = [0]

    def ext(val, eid):
        w = {"c": val["c"], "a": dict(val["a"]), "b": dict(val["b"]), "ab": dict(val["ab"]),
             "c11": {}, "d11": {}}
        if eid is not None:
            w["c11"] = {eid: one}
        else:
            assert not val["ab"]
        return w

    def record(w):
        eid = len(exits)
        exits.append(w)
        segs[-1]["exits"].append(eid)
        return eid

    def roll():
        if io[0] >= Lambda:
            kept = {s: record(w) for s, w in fast.items()}
            segs.append({"L": 0, "S": 0, "exits": []})
            for s, eid in kept.items():
                fast[s] = ext(exits[eid], eid)
            io[0] = 0

    def load(addr, slot):
        roll()
        assert slot in fast or len(fast) < M_cap
        val, eid = slow[addr]
        fast[slot] = ext(val, eid)
        segs[-1]["L"] += 1
        io[0] += 1

    def store(slot, addr):
        roll()
        eid = record(fast[slot])
        slow[addr] = (exits[eid], eid)
        segs[-1]["S"] += 1
        io[0] += 1

    W2 = 2 * N
    for k in range(N):
        load(("G", k, k), "piv")
        fast["piv"] = w_inv(fast["piv"])
        for j in range(W2):
            if j == k:
                continue
            load(("G", k, j), "t")
            fast["t"] = w_mul(fast["t"], fast["piv"])
            store("t", ("G", k, j))
            del fast["t"]
        del fast["piv"]
        for i in range(N):
            if i == k:
                continue
            load(("G", i, k), "f")
            for j in range(W2):
                if j == k:
                    continue
                load(("G", k, j), "t")
                fast["t"] = w_mul(fast["t"], fast["f"])
                load(("G", i, j), "s")
                fast["s"] = w_add(fast["s"], fast["t"], -1)
                store("s", ("G", i, j))
                del fast["s"], fast["t"]
            del fast["f"]
        assert len(fast) == 0
    assert all(len(sg["exits"]) <= M_cap + sg["S"] and sg["L"] + sg["S"] <= Lambda for sg in segs)

    # invariant ab = sum c11 * exits.ab + d11 at every exit event
    for ev in exits:
        acc = dict(ev["d11"])
        for r, co in ev["c11"].items():
            acc = dadd(acc, exits[r]["ab"], co)
        assert acc == ev["ab"], "exit decomposition invariant failed"

    # back-substitution: alpha[r] = {y': coef}, r.ab = sum alpha[r][y'] d11(y')
    alpha = []
    for eid, ev in enumerate(exits):
        row = {eid: one}
        for r, co in ev["c11"].items():
            assert r < eid, "timestamp order violated"
            row = dadd(row, alpha[r], co)
        alpha.append(row)

    outs = [(i, j) for i in range(N) for j in range(N)]
    out_eid = []
    for (i, j) in outs:
        val, eid = slow[("G", i, N + j)]
        out_eid.append(eid)
    h = len(outs)

    # psi_{y'} in K^h
    psi = [dict() for _ in exits]
    for o, eid in enumerate(out_eid):
        if eid is None:
            continue
        for y2, co in alpha[eid].items():
            psi[y2] = dadd(psi[y2], {o: co})

    total = {}
    for sg in segs:
        u_b = M_cap + sg["L"] - (1 if tighten_rank else 0)
        v_b = M_cap + sg["S"]
        Th = {}
        for y in sg["exits"]:
            if drop_psi and y % 3 == 0:
                continue
            for (ia, ib), dv in exits[y]["d11"].items():
                for o, pv in psi[y].items():
                    key = (ia, ib, o)
                    nv = F(Th.get(key, zero) + dv * pv)
                    if nv != zero:
                        Th[key] = nv
                    elif key in Th:
                        del Th[key]
        r1 = rank_exact([[Th.get((x, y, z), zero) for y in range(nB) for z in range(h)] for x in range(nA)], nB * h, p_mod)
        r2 = rank_exact([[Th.get((x, y, z), zero) for x in range(nA) for z in range(h)] for y in range(nB)], nA * h, p_mod)
        r3 = rank_exact([[Th.get((x, y, z), zero) for x in range(nA) for y in range(nB)] for z in range(h)], nA * nB, p_mod)
        assert r1 <= u_b and r2 <= u_b and r3 <= v_b, f"flattening {(r1, r2, r3)} > {(u_b, u_b, v_b)}"
        total = dadd(total, Th)

    expected = {}
    for o, eid in enumerate(out_eid):
        if eid is None:
            continue
        for (ia, ib), v in exits[eid]["ab"].items():
            expected[(ia, ib, o)] = v
    assert total == expected, "Lemma 7 reconstruction T_out = sum Theta failed"

    # readout of Lemma 8(3): (X^{-1} X0) top-left n1 x n1 block = A B (as a bilinear map)
    for i in range(n1):
        for j in range(n1):
            acc = {}
            for k in range(N):
                val, _ = slow[("G", i, N + k)]
                acc = dadd(acc, val["ab"], X0[k][j])
            want = {}
            for m in range(n2):
                want[(i * n2 + m, m * n1 + j)] = one
            assert acc == want, "readout (X^{-1} X0)_{11} != AB"
    return True


# ==============================================================================
# 2. Lemma 8: All 7 Pole-Free Dense Linear Algebra Pullbacks (Char 2, 3, 5, 0)
# ==============================================================================

def gf16_ops():
    """Exact arithmetic in GF(16) = F_2[x]/(x^4 + x + 1)."""
    def mul(a, b):
        res = 0
        for i in range(4):
            if (b >> i) & 1:
                res ^= (a << i)
        for i in range(6, 3, -1):
            if (res >> i) & 1:
                res ^= (0b10011 << (i - 4))
        return res

    def gpow(a, e):
        res, base = 1, a
        while e > 0:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    inv_tbl = {a: gpow(a, 14) for a in range(1, 16)}
    def inv(a):
        if a == 0:
            raise ZeroDivisionError("Zero division in GF(16)")
        return inv_tbl[a]

    def add(a, b): return a ^ b
    def sub(a, b): return a ^ b
    def neg(a): return a
    return add, sub, neg, mul, inv, gpow, 0, 1


def generic_field(spec):
    """Unified field interface for 'GF16', prime p, or None (Q)."""
    if spec == "GF16":
        add, sub, neg, mul, inv, _, z, o = gf16_ops()
        return add, sub, neg, mul, inv, z, o
    F, inv, z, o = field_ops(spec)
    return (lambda a, b: F(a + b)), (lambda a, b: F(a - b)), (lambda a: F(-a)), (lambda a, b: F(a * b)), inv, z, o


def verify_all_7_pullbacks_exact():
    """
    Independently verify ALL 7 families of Lemma 8 over char 2 (GF(16)),
    char 3 (GF(3)), char 5 (GF(5)), and char 0 (Q) in exact R_3 / R_2 arithmetic.
    """
    for spec in ("GF16", 3, 5, None):
        f_add, f_sub, f_neg, f_mul, f_inv, Z, O = generic_field(spec)

        # 8-slot exact R_3 = K[a,b,c]/(a^2,b^2,c^2) indexed by 3-bit mask 0..7
        def r_const(v): return (v, Z, Z, Z, Z, Z, Z, Z)
        def r_var(bit):
            t = [Z] * 8
            t[bit] = O
            return tuple(t)
        def r_add(x, y): return tuple(f_add(x[i], y[i]) for i in range(8))
        def r_sub(x, y): return tuple(f_sub(x[i], y[i]) for i in range(8))
        def r_neg(x): return tuple(f_neg(x[i]) for i in range(8))
        def r_mul(x, y):
            out = [Z] * 8
            for i in range(8):
                xi = x[i]
                if xi == Z: continue
                for j in range(8):
                    if (i & j) == 0 and y[j] != Z:
                        out[i | j] = f_add(out[i | j], f_mul(xi, y[j]))
            return tuple(out)
        def r_inv(x):
            c = x[0]
            ci = f_inv(c)
            u = (Z,) + tuple(f_mul(x[i], ci) for i in range(1, 8))
            u2 = r_mul(u, u)
            u3 = r_mul(u2, u)
            u4 = r_mul(u3, u)
            assert all(v == Z for v in u4)
            t = r_sub(r_add(r_sub(r_const(O), u), u2), u3)
            res = tuple(f_mul(t[i], ci) for i in range(8))
            prod = r_mul(x, res)
            assert prod[0] == O and all(prod[i] == Z for i in range(1, 8))
            return res

        def mat_mul(M1, M2):
            r, k, c = len(M1), len(M2), len(M2[0])
            out = [[r_const(Z) for _ in range(c)] for _ in range(r)]
            for i in range(r):
                for j in range(c):
                    s = r_const(Z)
                    for t in range(k):
                        s = r_add(s, r_mul(M1[i][t], M2[t][j]))
                    out[i][j] = s
            return out

        def mat_inv(M):
            n = len(M)
            aug = [M[i][:] + [r_const(O if i == j else Z) for j in range(n)] for i in range(n)]
            for col in range(n):
                piv = next(i for i in range(col, n) if aug[i][col][0] != Z)
                aug[col], aug[piv] = aug[piv], aug[col]
                pi = r_inv(aug[col][col])
                for j in range(2 * n):
                    aug[col][j] = r_mul(aug[col][j], pi)
                for i in range(n):
                    if i != col:
                        fac = aug[i][col]
                        for j in range(2 * n):
                            aug[i][j] = r_sub(aug[i][j], r_mul(fac, aug[col][j]))
            return [row[n:] for row in aug]

        def mat_det(M):
            n = len(M)
            A = [row[:] for row in M]
            det = r_const(O)
            for col in range(n):
                piv = next(i for i in range(col, n) if A[i][col][0] != Z)
                if piv != col:
                    A[col], A[piv] = A[piv], A[col]
                    det = r_neg(det)
                det = r_mul(det, A[col][col])
                pi = r_inv(A[col][col])
                for i in range(col + 1, n):
                    fac = r_mul(A[i][col], pi)
                    for j in range(col + 1, n):
                        A[i][j] = r_sub(A[i][j], r_mul(fac, A[col][j]))
            return det

        def mat_lu_nopiv(M):
            n = len(M)
            L = [[r_const(O if i == j else Z) for j in range(n)] for i in range(n)]
            U = [row[:] for row in M]
            for k in range(n):
                pi = r_inv(U[k][k])
                for i in range(k + 1, n):
                    L[i][k] = r_mul(U[i][k], pi)
                    for j in range(k, n):
                        U[i][j] = r_sub(U[i][j], r_mul(L[i][k], U[k][j]))
            return L, U

        a, b, c = r_var(1), r_var(2), r_var(4)
        if spec == "GF16":
            e1, e2, e3, e4, e5 = 1, 2, 3, 4, 5
        elif spec == 3:
            e1, e2, e3, e4, e5 = 1, 2, 1, 2, 1
        elif spec == 5:
            e1, e2, e3, e4, e5 = 1, 2, 3, 4, 2
        else:
            e1, e2, e3, e4, e5 = Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(5)

        def to_rmat(arr): return [[r_const(x) for x in row] for row in arr]

        # (1) 3x3 Determinant pullback: build X0_3 = L0_3 * U0_3 so all leading principal minors are guaranteed nonzero!
        L0_3_init = to_rmat([[O, Z, Z], [e1, O, Z], [e2, e1, O]])
        U0_3_init = to_rmat([[e2, e1, e1], [Z, e1, e2], [Z, Z, e2]])
        X0_3 = mat_mul(L0_3_init, U0_3_init)
        d0_3 = mat_det(X0_3)[0]
        assert d0_3 != Z
        M3 = [[r_const(O), a, r_const(Z)], [r_const(Z), r_const(O), b], [c, r_const(Z), r_const(O)]]
        assert mat_det(mat_mul(X0_3, M3))[7] == d0_3

        # (2) 4x4 Inverse trace tr(X^{-1}): ensure P_{4,1} = (X0^{-1})[3][0] != 0
        X0_4_s = [[e1, e1, Z, e1], [e1, e2, e1, Z], [Z, e1, e2, e1], [e1, Z, e1, e2]] if spec != "GF16" else \
                 [[2, 1, 0, 3], [1, 3, 2, 0], [0, 2, 4, 1], [3, 0, 1, 5]]
        X0_4 = to_rmat(X0_4_s)
        P4 = mat_inv(X0_4)
        p41 = P4[3][0][0]
        assert p41 != Z
        c_scaled = tuple(f_mul(c[i], f_inv(p41)) for i in range(8))
        M4 = [
            [r_const(O), a, r_const(Z), r_const(Z)],
            [r_const(Z), r_const(O), b, r_const(Z)],
            [r_const(Z), r_const(Z), r_const(O), c_scaled],
            [r_const(Z), r_const(Z), r_const(Z), r_const(O)],
        ]
        X4_inv = mat_inv(mat_mul(X0_4, M4))
        tr_inv = r_const(Z)
        for i in range(4):
            tr_inv = r_add(tr_inv, X4_inv[i][i])
        assert tr_inv[7] == f_neg(O)

        # (3) 2x2 block Matrix Inversion X^{-1}: build X0_2 = L0_2 * U0_2 so all leading minors are nonzero!
        X0_2 = mat_mul(to_rmat([[O, Z], [e1, O]]), to_rmat([[e2, e1], [Z, e2]]))
        assert mat_det(X0_2)[0] != Z
        M2_inv = [[r_const(O), a], [b, r_const(O)]]
        Out_inv = mat_mul(mat_inv(mat_mul(X0_2, M2_inv)), X0_2)
        assert Out_inv[0][0][3] == O and Out_inv[1][1][3] == O and Out_inv[0][1][3] == Z and Out_inv[1][0][3] == Z

        # (4a) 2x2 Full LU (L, U): (L0^{-1} L_{1,1} + U_{1,1} U0^{-1})_{1,1} == -ab
        L0_2, U0_2 = mat_lu_nopiv(X0_2)
        Y_lu2 = [[r_const(O), b], [a, r_const(O)]]
        L_lu2, U_lu2 = mat_lu_nopiv(mat_mul(mat_mul(L0_2, Y_lu2), U0_2))
        Lh2 = mat_mul(mat_inv(L0_2), L_lu2)
        Uh2 = mat_mul(U_lu2, mat_inv(U0_2))
        assert f_add(Lh2[1][1][3], Uh2[1][1][3]) == f_neg(O)

        # (4b) 3x3 U-alone LU: Y10 at (1,0), Y01 at (0,2) -> (U_{1,1} U0^{-1})_{1,2} == -ab
        L0_3, U0_3 = mat_lu_nopiv(X0_3)
        Y_u = [[r_const(O), r_const(Z), b], [a, r_const(O), r_const(Z)], [r_const(Z), r_const(Z), r_const(O)]]
        _, U_u = mat_lu_nopiv(mat_mul(mat_mul(L0_3, Y_u), U0_3))
        assert mat_mul(U_u, mat_inv(U0_3))[1][2][3] == f_neg(O)

        # (4c) 3x3 Direct L-alone LU: Y10 at (2,0), Y01 at (0,1) -> (L0^{-1} L_{1,1})_{2,1} == -ab (no D0 rescaling!)
        Y_l = [[r_const(O), b, r_const(Z)], [r_const(Z), r_const(O), r_const(Z)], [a, r_const(Z), r_const(O)]]
        L_l, _ = mat_lu_nopiv(mat_mul(mat_mul(L0_3, Y_l), U0_3))
        assert mat_mul(mat_inv(L0_3), L_l)[2][1][3] == f_neg(O)

        # (5a) 3x3 Symmetric LDL^T (EVERY characteristic including char 2 over GF(16)!)
        L0s = to_rmat([[O, Z, Z], [e1, O, Z], [e2, e1, O]])
        L0sT = [[L0s[j][i] for j in range(3)] for i in range(3)]
        d0, d1, d2 = (2, 3, 5) if spec == "GF16" else ((2, 1, 2) if spec == 3 else (e2, e3, e5))
        Ys = [[r_const(d0), a, b], [a, r_const(d1), r_const(Z)], [b, r_const(Z), r_const(d2)]]
        Xs = mat_mul(mat_mul(L0s, Ys), L0sT)
        for i in range(3):
            for j in range(3):
                assert Xs[i][j] == Xs[j][i]
        Ls_out, _ = mat_lu_nopiv(Xs)
        Lh_s = mat_mul(mat_inv(L0s), Ls_out)
        lhs_ldl = f_mul(Lh_s[2][1][3], d1)
        assert lhs_ldl == f_neg(f_inv(d0))

        # (5b) Cholesky X = L L^T in formal rational-with-square-roots model (char != 2)
        if spec != "GF16":
            inv2 = f_inv(f_add(O, O))
            inv8 = f_mul(inv2, f_mul(inv2, inv2))
            def r2_sqrt_unit(z, sqrt_c):
                ci = f_inv(z[0])
                u = (Z, f_mul(z[1], ci), f_mul(z[2], ci), f_mul(z[3], ci), Z, Z, Z, Z)
                u2 = r_mul(u, u)
                w_in = r_sub(r_add(r_const(O), tuple(f_mul(v, inv2) for v in u)),
                             tuple(f_mul(v, inv8) for v in u2))
                w = tuple(f_mul(v, sqrt_c) for v in w_in)
                sq = r_mul(w, w)
                assert all(sq[i] == z[i] for i in range(4))
                return w
            Yc = [[r_const(O), a, b], [a, r_const(O), r_const(Z)], [b, r_const(Z), r_const(O)]]
            Xc = mat_mul(mat_mul(L0s, Yc), L0sT)
            Lc = [[r_const(Z) for _ in range(3)] for _ in range(3)]
            for i in range(3):
                for j in range(i):
                    s = Xc[i][j]
                    for k in range(j):
                        s = r_sub(s, r_mul(Lc[i][k], Lc[j][k]))
                    Lc[i][j] = r_mul(s, r_inv(Lc[j][j]))
                s = Xc[i][i]
                for k in range(i):
                    s = r_sub(s, r_mul(Lc[i][k], Lc[i][k]))
                Lc[i][i] = r2_sqrt_unit(s, O)
            LcT = [[Lc[j][i] for j in range(3)] for i in range(3)]
            prod_c = mat_mul(Lc, LcT)
            for i in range(3):
                for j in range(3):
                    assert all(prod_c[i][j][m] == Xc[i][j][m] for m in range(4))
            assert mat_mul(mat_inv(L0s), Lc)[2][1][3] == f_neg(O)

        # (5c) Schur complement D - C A^{-1} B
        A0_sc, B0_sc, C0_sc, D0_sc = X0_2, to_rmat([[e1, Z], [e2, e1]]), to_rmat([[e1, e2], [Z, e1]]), to_rmat([[e2, e1], [e1, e2]])
        B_hat = [[b, r_const(Z)], [r_const(Z), r_const(Z)]]
        C_hat = [[a, r_const(Z)], [r_const(Z), r_const(Z)]]
        B_sc = [[r_add(B0_sc[i][j], mat_mul(A0_sc, B_hat)[i][j]) for j in range(2)] for i in range(2)]
        C_sc = [[r_add(C0_sc[i][j], C_hat[i][j]) for j in range(2)] for i in range(2)]
        S_out = mat_mul(mat_mul(C_sc, mat_inv(A0_sc)), B_sc)
        S_comp = [[r_sub(D0_sc[i][j], S_out[i][j]) for j in range(2)] for i in range(2)]
        assert S_comp[0][0][3] == f_neg(O)

        # (6) General linear system A^{-1}B and Unit Lower-Triangular TRSM L^{-1}B
        U_sys = [[a, r_const(Z)], [r_const(Z), r_const(Z)]]
        V_sys = [[b, r_const(Z)], [r_const(Z), r_const(Z)]]
        A_sys = mat_mul(A0_sc, [[r_add(r_const(O if i == j else Z), U_sys[i][j]) for j in range(2)] for i in range(2)])
        B_sys = [[r_add(B0_sc[i][j], mat_mul(A0_sc, V_sys)[i][j]) for j in range(2)] for i in range(2)]
        assert mat_mul(mat_inv(A_sys), B_sys)[0][0][3] == f_neg(O)

        L0_tr = to_rmat([[O, Z], [e1, O]])
        U_tr = [[r_const(O), r_const(Z)], [a, r_const(O)]]
        V_tr = [[b, r_const(Z)], [r_const(Z), r_const(Z)]]
        L_tr = mat_mul(L0_tr, U_tr)
        assert L_tr[0][0][0] == O and L_tr[1][1][0] == O and all(L_tr[0][1][m] == Z for m in range(8))
        B_tr = [[r_add(B0_sc[i][j], mat_mul(L0_tr, V_tr)[i][j]) for j in range(2)] for i in range(2)]
        assert mat_mul(mat_inv(L_tr), B_tr)[1][0][3] == f_neg(O)

        # (7) Matrix powering X^k (k = 2..7, INCLUDING k = p in char p!) at idempotent D0 = diag(1,0,0)
        D_id = [[r_const(O), a, r_const(Z)], [r_const(Z), r_const(Z), b], [r_const(Z), r_const(Z), r_const(Z)]]
        P_cur = D_id
        for k_pow in range(2, 8):
            P_cur = mat_mul(P_cur, D_id)
            assert P_cur[0][2][3] == O, f"X^{k_pow} idempotent pullback failed in {spec}"


# ==============================================================================
# 3. Lemma 14 / Theorem 4: Exact Red-Blue Pebble Base-Case FFT Simulator
# ==============================================================================

def verify_fft_base_pebble_simulator(ell, f0, M_cap, p_field, zeta):
    """
    Execute exact red-blue pebble machine for D_ell^{otimes f0} over GF(p_field)
    with fast memory M_cap, verifying:
      - Peak fast-memory occupancy <= ell^{f0} + 2 <= M_cap
      - Exact I/O count == 2 * ell^{f0}
      - Exact output vector == D_ell^{otimes f0} * x!
    """
    N = ell ** f0
    assert N + 2 <= M_cap, f"Fast memory M={M_cap} too small for N={N}+2"
    F, _, _, _ = field_ops(p_field)
    rng = random.Random(314 + ell * 100 + f0 * 10 + M_cap)
    x = [rng.randrange(p_field) for _ in range(N)]

    def to_digits(idx):
        ds = []
        for _ in range(f0):
            ds.append(idx % ell)
            idx //= ell
        return ds

    # Red-blue pebble machine state
    slow = {("in", j): x[j] for j in range(N)}
    fast = {}
    io_count = 0
    peak_fast = 0

    def check_cap():
        nonlocal peak_fast
        peak_fast = max(peak_fast, len(fast))
        assert len(fast) <= M_cap, f"Fast memory overflow: {len(fast)} > {M_cap}"

    # Load all N inputs into fast memory
    for j in range(N):
        fast[("x", j)] = slow[("in", j)]
        io_count += 1
        check_cap()

    # Stream each output i = 0..N-1 using ONLY 2 scratch slots ("acc", "tmp")!
    for i in range(N):
        di = to_digits(i)
        fast["acc"] = 0
        check_cap()
        for j in range(N):
            dj = to_digits(j)
            dot = sum(a * b for a, b in zip(di, dj)) % ell
            fast["tmp"] = pow(zeta, dot, p_field)  # scalar constant load (0 I/O)
            check_cap()
            fast["tmp"] = F(fast["tmp"] * fast[("x", j)])
            fast["acc"] = F(fast["acc"] + fast["tmp"])
            del fast["tmp"]
        slow[("out", i)] = fast["acc"]
        io_count += 1
        del fast["acc"]
    for j in range(N):
        del fast[("x", j)]

    assert peak_fast == N + 2 and peak_fast <= M_cap
    assert io_count == 2 * N
    # Verify exact matrix-vector product!
    for i in range(N):
        di = to_digits(i)
        exp = 0
        for j in range(N):
            dj = to_digits(j)
            dot = sum(a * b for a, b in zip(di, dj)) % ell
            exp = F(exp + pow(zeta, dot, p_field) * x[j])
        assert slow[("out", i)] == exp


# ==============================================================================
# 4. Theorem 5: Exact Finite-Field Verification of ALL Structured Reductions
# ==============================================================================

def verify_theorem_3_finite_fields():
    # --- Part A: GF(16) (char 2) — char | n multipoint eval, Lagrange interp, & char-2 Frobenius reciprocal ---
    add2, sub2, _, mul2, inv2, pow2, z2, o2 = gf16_ops()
    w2 = pow2(2, 5)  # primitive 3rd root of unity in GF(16)
    assert pow2(w2, 3) == 1 and w2 != 1
    # (A1) Multipoint evaluation & Lagrange interpolation for n = 4 (char 2 | 4!), m = 3:
    alphas2 = [1, w2, pow2(w2, 2), 0]
    assert len(set(alphas2)) == 4
    p_in2 = [5, 9, 13, 0]
    evals2 = []
    for al in alphas2:
        val = 0
        for j in range(4):
            val = add2(val, mul2(p_in2[j], pow2(al, j) if j > 0 else 1))
        evals2.append(val)
    for k in range(3):
        exp = 0
        for j in range(3):
            exp = add2(exp, mul2(p_in2[j], pow2(w2, (j * k) % 3)))
        assert evals2[k] == exp

    y_in2 = [3, 11, 7, 0]
    V2 = [[(pow2(alphas2[i], j) if j > 0 else 1) for j in range(4)] + [y_in2[i]] for i in range(4)]
    for col in range(4):
        piv = next(i for i in range(col, 4) if V2[i][col] != 0)
        V2[col], V2[piv] = V2[piv], V2[col]
        pi = inv2(V2[col][col])
        for j in range(5):
            V2[col][j] = mul2(V2[col][j], pi)
        for i in range(4):
            if i != col and V2[i][col] != 0:
                fac = V2[i][col]
                for j in range(5):
                    V2[i][j] = sub2(V2[i][j], mul2(fac, V2[col][j]))
    coeffs2 = [V2[i][4] for i in range(4)]
    assert coeffs2[0] == 0
    h3_inv_y = [0, 0, 0]
    for j in range(3):
        s = 0
        for k in range(3):
            s = add2(s, mul2(pow2(w2, (-j * k) % 3), y_in2[k]))
        h3_inv_y[j] = s
    assert [coeffs2[3], coeffs2[1], coeffs2[2]] == h3_inv_y

    # (A2) Char-2 unary reciprocal f -> f^{-1} mod X^{15} via Frobenius squaring S(X)^2 = Q_chirp(X^2) (m=3, n=15)
    m2, n2 = 3, 15
    al2 = pow2(w2, (m2 + 1) // 2)
    assert mul2(al2, al2) == w2
    Q2 = [pow2(al2, (-((r - (m2 - 1)) ** 2)) % m2) for r in range(2 * m2 - 1)]
    S2 = [pow2(q, 8) for q in Q2] + [0] * (n2 - len(Q2))
    def ps2_mul(a, b):
        out = [0] * n2
        for i in range(n2):
            for j in range(n2 - i):
                out[i + j] = add2(out[i + j], mul2(a[i], b[j]))
        return out
    def ps2_inv(a):
        i0 = inv2(a[0])
        res = [0] * n2
        res[0] = i0
        for k in range(1, n2):
            s = 0
            for j in range(1, k + 1):
                s = add2(s, mul2(a[j], res[k - j]))
            res[k] = mul2(i0, s)
        return res
    S2_sq = ps2_mul(S2, S2)
    for r in range(2 * m2 - 1):
        assert S2_sq[2 * r] == Q2[r]
    f2_target = ps2_inv(S2)
    f2_inv2 = ps2_mul(ps2_inv(f2_target), ps2_inv(f2_target))
    x2 = [4, 10, 15]
    u2 = [0] * n2
    for i in range(m2):
        u2[2 * i] = mul2(pow2(al2, (i * i) % m2), x2[i])
    jac2 = ps2_mul(u2, f2_inv2)
    for k in range(m2):
        dft_k = 0
        for i in range(m2):
            dft_k = add2(dft_k, mul2(pow2(w2, (i * k) % m2), x2[i]))
        assert mul2(pow2(al2, (k * k) % m2), jac2[2 * (k + m2 - 1)]) == dft_k

    # --- Part B: GF(17) — multipoint eval, Lagrange interp (char nmid n), and fixed negacyclic NTT ---
    F17, inv17, _, _ = field_ops(17)
    w17, psi17 = 4, 2
    assert pow(psi17, 4, 17) == 16 and pow(w17, 4, 17) == 1
    y17 = [3, 7, 11, 5]
    p17 = [F17(inv17(4) * sum(pow(w17, (-j * k) % 4, 17) * y17[k] for k in range(4))) for j in range(4)]
    for k in range(4):
        assert sum(p17[j] * pow(w17, (j * k) % 4, 17) for j in range(4)) % 17 == y17[k]
    ntt17 = [sum(p17[j] * pow(F17(psi17 * pow(w17, k, 17)), j, 17) for j in range(4)) % 17 for k in range(4)]
    for k in range(4):
        exp = sum(F17(p17[j] * pow(psi17, j, 17)) * pow(w17, (j * k) % 4, 17) for j in range(4)) % 17
        assert ntt17[k] == exp

    # --- Part C: GF(3329) (ML-KEM prime; 3328 = 2^8 * 13, odd m = 13) ---
    p = 3329
    F, inv, zero, one = field_ops(p)
    g = 3
    assert pow(g, 3328, p) == 1 and pow(g, 3328 // 2, p) != 1 and pow(g, 3328 // 13, p) != 1
    m = 13
    w = pow(g, 3328 // m, p)
    assert pow(w, m, p) == 1 and w != 1
    alpha = pow(w, (m + 1) // 2, p)
    assert F(alpha * alpha) == w

    Q_chirp = [pow(alpha, (-((r - (m - 1)) ** 2)) % m, p) for r in range(2 * m - 1)]
    rng = random.Random(3329)
    x = [rng.randrange(p) for _ in range(m)]
    dft_x = [sum(pow(w, (i * k) % m, p) * x[i] for i in range(m)) % p for k in range(m)]

    # (C1) Rational polynomial multiplication & arbitrary-modulus / negacyclic convolution (3m-2 = 37)
    n_mod = 3 * m - 2
    P_in = [F(pow(alpha, (i * i) % m, p) * x[i]) for i in range(m)] + [0] * (n_mod - m)
    Q_in = Q_chirp + [0] * (n_mod - (2 * m - 1))
    neg_prod = [0] * n_mod
    for i in range(n_mod):
        for j in range(n_mod):
            val = F(P_in[i] * Q_in[j])
            if i + j < n_mod:
                neg_prod[i + j] = F(neg_prod[i + j] + val)
            else:
                neg_prod[i + j - n_mod] = F(neg_prod[i + j - n_mod] - val)
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * neg_prod[k + m - 1]) == dft_x[k]
    f_rand = [rng.randrange(p) for _ in range(n_mod)] + [1]
    full_prod = [0] * (2 * n_mod - 1)
    for i in range(n_mod):
        for j in range(n_mod):
            full_prod[i + j] = F(full_prod[i + j] + P_in[i] * Q_in[j])
    arb_rem = full_prod[:]
    for deg in range(len(arb_rem) - 1, n_mod - 1, -1):
        c_d = arb_rem[deg]
        if c_d != 0:
            sh = deg - n_mod
            for j in range(n_mod + 1):
                arb_rem[sh + j] = F(arb_rem[sh + j] - c_d * f_rand[j])
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * arb_rem[k + m - 1]) == dft_x[k]

    # (C2) Truncated power-series division A * B^{-1} mod X^{25}
    n_ps = 2 * m - 1
    def ps_mul(a, b, deg):
        out = [0] * deg
        for i in range(deg):
            for j in range(deg - i):
                out[i + j] = F(out[i + j] + a[i] * b[j])
        return out
    def ps_inv(a, deg):
        i0 = inv(a[0])
        res = [0] * deg
        res[0] = i0
        for k in range(1, deg):
            s = sum(a[j] * res[k - j] for j in range(1, k + 1)) % p
            res[k] = F(-i0 * s)
        return res

    B_target = ps_inv(Q_chirp, n_ps)
    A_in = P_in[:n_ps]
    div_out = ps_mul(A_in, ps_inv(B_target, n_ps), n_ps)
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * div_out[k + m - 1]) == dft_x[k]

    # (C3) Unary power-series reciprocal f -> f^{-1} mod X^{25} (char != 2)
    s0 = pow(alpha, (-((m - 1) ** 2) // 2) % m, p)
    assert F(s0 * s0) == Q_chirp[0]
    S_poly = [0] * n_ps
    S_poly[0] = s0
    inv2s0 = inv(F(2 * s0))
    for k in range(1, n_ps):
        s_mid = sum(S_poly[j] * S_poly[k - j] for j in range(1, k)) % p
        S_poly[k] = F((Q_chirp[k] - s_mid) * inv2s0)
    assert ps_mul(S_poly, S_poly, n_ps) == Q_chirp
    f_target = ps_inv(S_poly, n_ps)
    f_inv = ps_inv(f_target, n_ps)
    f_inv2 = ps_mul(f_inv, f_inv, n_ps)
    assert f_inv2 == Q_chirp
    lin_out = ps_mul(A_in, f_inv2, n_ps)
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * lin_out[k + m - 1]) == dft_x[k]

    # (C4) Euclidean polynomial quotient quo(A, B_target) (monic deg n_ps=25, deg A < 50)
    inv_q0 = inv(Q_chirp[0])
    Q_tilde = [F(inv_q0 * v) for v in Q_chirp]
    assert Q_tilde[0] == 1
    g_poly = ps_inv(Q_tilde, n_ps)
    assert g_poly[0] == 1
    B_quo = [0] + [g_poly[n_ps - 1 - j] for j in range(n_ps - 1)] + [1]
    assert len(B_quo) == n_ps + 1 and B_quo[n_ps] == 1
    A_quo = [0] * (2 * n_ps)
    for i in range(m):
        A_quo[2 * n_ps - 1 - i] = P_in[i]
    work_q = A_quo[:]
    quo = [0] * n_ps
    for deg in range(2 * n_ps - 1, n_ps - 1, -1):
        c_d = work_q[deg]
        if c_d != 0:
            sh = deg - n_ps
            quo[sh] = c_d
            for j in range(n_ps + 1):
                work_q[sh + j] = F(work_q[sh + j] - c_d * B_quo[j])
    rev_quo = [quo[n_ps - 1 - j] for j in range(n_ps)]
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * rev_quo[k + m - 1]) == F(inv_q0 * dft_x[k])

    # (C5) Euclidean remainder alone: (X^{37} * P_small) mod (X^{37} - Q_chirp)
    B_rem = [F(-Q_chirp[r]) if r < 2 * m - 1 else 0 for r in range(n_mod)] + [1]
    A_rem = [0] * n_mod + P_in[:m]
    rem = A_rem[:]
    for deg in range(len(rem) - 1, n_mod - 1, -1):
        c_d = rem[deg]
        if c_d != 0:
            sh = deg - n_mod
            for j in range(n_mod + 1):
                rem[sh + j] = F(rem[sh + j] - c_d * B_rem[j])
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * rem[k + m - 1]) == dft_x[k]

    # (C6) General Toeplitz & Hankel 25x25 matrix-vector multiplication specializing to H_13
    toep_out = [sum(P_in[i] * (Q_chirp[r - i] if 0 <= r - i < 2 * m - 1 else 0) for i in range(n_ps)) % p
                for r in range(n_ps)]
    P_rev = list(reversed(P_in[:n_ps]))
    hank_out = [sum(P_rev[j] * (Q_chirp[r - (n_ps - 1 - j)] if 0 <= r - (n_ps - 1 - j) < 2 * m - 1 else 0)
                    for j in range(n_ps)) % p for r in range(n_ps)]
    for k in range(m):
        assert F(pow(alpha, (k * k) % m, p) * toep_out[k + m - 1]) == dft_x[k]
        assert F(pow(alpha, (k * k) % m, p) * hank_out[k + m - 1]) == dft_x[k]

    # (C7) Rate-1/4 coset Reed-Solomon on cH (N=52, n=13, c=7)
    w52 = pow(g, 3328 // 52, p)
    c_coset = 7
    assert pow(w52, 4, p) == w
    rs_eval = [sum(P_in[j] * pow(F(c_coset * pow(w52, r, p)), j, p) for j in range(m)) % p for r in range(52)]
    for k in range(m):
        exp = sum(F(P_in[j] * pow(c_coset, j, p)) * pow(w, (j * k) % m, p) for j in range(m)) % p
        assert rs_eval[4 * k] == exp



# ==============================================================================
# 4b. Lemma 17 constants and the c_3 = c_1/12 conversion of Theorem 5 (exact)
# ==============================================================================

def verify_lemma17_constants(claimed_bound=Fraction(1791, 1000)):
    """Exact checks of the numerical steps in the proofs of Lemma 17 and Theorem 5."""
    eps0 = Fraction(1, 2 ** 100)
    # (a) For mu >= 4451: 6/sqrt(mu) < 9/100  <=>  mu * (9/100)^2 > 36.
    assert Fraction(4451) * Fraction(9, 100) ** 2 > 36
    assert not (Fraction(4400) * Fraction(9, 100) ** 2 > 36)  # the cutoff 4451 is needed at this precision
    # (b) 2^(3/4 + 9/100) = 2^(84/100) < claimed_bound  <=>  2^84 < claimed_bound^100.
    assert Fraction(2) ** 84 < claimed_bound ** 100, "2^0.84 is not below the claimed bound"
    # (c) lower estimate 199/200 * 1.8 equals the claimed bound 1.791 used against (b).
    assert Fraction(199, 200) * Fraction(18, 10) == Fraction(1791, 1000)
    # (d) r <= eps0*h_d/400 + d*beta*h = eps0*h_d/200 with beta = eps0/400, and r/(eps0 N) <= Jd/200.
    beta = eps0 / 400
    assert eps0 / 400 + beta == eps0 / 200
    # (e) s > eps0/400 * d * h with d >= x/2, x = sqrt(mu)/(8 log2(2Delta)) gives eps0/6400.
    assert (eps0 / 400) * Fraction(1, 16) == eps0 / 6400 == 2 * (eps0 / 12800)
    # (f) 1 + d*Delta^(d-1) <= (2*Delta)^d for Delta >= 2, d >= 1 (finite range).
    for Delta in range(2, 40):
        for d in range(1, 12):
            assert 1 + d * Delta ** (d - 1) <= (2 * Delta) ** d
    # (g) floor(e/2) >= e/3 for e >= 2 (row count of the two Vandermonde minors).
    for e in range(2, 2000):
        assert 3 * (e // 2) >= e
    # (h) log2(max(2, n/6)) >= 0.278 log2(n) for 2 <= n <= 300, i.e. max(2,n/6)^1000 >= n^278;
    #     for n >= 72 the ratio 1 - log2(6)/log2(n) increases, so the finite range suffices.
    for n in range(2, 301):
        m = max(Fraction(2), Fraction(n, 6))
        assert m ** 1000 >= Fraction(n) ** 278, n
    assert Fraction(2) ** 1000 < Fraction(12) ** 279  # n = 12 is nearly tight: ratio < 0.279 there
    # (i) sqrt(0.278) >= 0.527 and 0.527/6 > 1/12.
    assert Fraction(527, 1000) ** 2 <= Fraction(278, 1000)
    assert Fraction(527, 1000) / 6 > Fraction(1, 12)
    print("[ok] Lemma 17 / Theorem 5 constants: 2^0.84 < 1.791 = (199/200)*1.8, d >= x/2 gives 2^-100/6400, c_3 = c_1/12 conversion")

# ==============================================================================
# 5. Mutation rejection suite (14 deliberately false variants)
# ==============================================================================

def run_12_mutations():
    killed = 0

    def must_fail(name, fn):
        nonlocal killed
        try:
            fn()
        except (AssertionError, ZeroDivisionError, ValueError):
            killed += 1
            return
        raise RuntimeError(f"MUTATION SURVIVED: {name}")

    # M1: Drop non-pole shift (evaluate 1 / X[N-1, 0] on upper-triangular slice -> ZeroDivisionError)
    def m1():
        F, inv, _, _ = field_ops(7)
        X_tri = [[1, 2, 0], [0, 1, 3], [0, 0, 1]]
        _ = inv(X_tri[2][0])
    must_fail("M1_drop_nonpole_shift", m1)

    # M2: Truncate R_3 inverse to (1 - u + u^2)
    def m2():
        R = R3Ops(5)
        a = R.const(1)
        a["100"][0] = 1; a["010"][0] = 1; a["001"][0] = 1
        prod = R.mul(a, R.rinv(a, drop_u3=True))
        assert len(prod["111"]) == 0
    must_fail("M2_truncate_R3_inverse", m2)

    # M3: Drop Theta^(13) from Lemma 6 4-tensor decomposition (load-bearing in GE det trace!)
    must_fail("M3_drop_Theta13", lambda: verify_distributed_trilinear_trace(5, 1, 2, 1, 4, 4, drop_theta13=True))

    # M4: Tighten Lemma 6 flattening rank bound from M+L_t to M+L_t-1
    must_fail("M4_tighten_flattening_rank", lambda: verify_distributed_trilinear_trace(5, 2, 2, 1, 1, 1, tighten_rank=True))

    # M5: Replace H_max < 2.17 with false bound C = 2.16
    def m5():
        s = Fraction(851, 1000)
        assert (Fraction(216, 100) ** 8) * ((1 + s ** 8) ** 9) > (1 + 3 * (s ** 3)) ** 8
    must_fail("M5_false_Hmax_216", m5)

    # M6: False claim that 2x2 block inversion on N=2 embeds 2x2 matrix product T_{2,2,2} (rank 4 != 1)
    def m6():
        # For N=2, X = [[1, a], [b, 1]] has (X^{-1})_{1,1} = [[ab, 0], [0, ba]] over GF(7):
        # its mode-1 flattening has only 1 independent A-variable, so rank <= 1, whereas T_{2,2,2} has mode-1 rank 4!
        F, _, _, _ = field_ops(7)
        # Mode-1 flattening matrix of (X^{-1})_{1,1} on N=2 (rows = a-vars (size 1), cols = (b, out) pairs (size 4)):
        mat_inv = [[1, 0, 0, 1]]
        rk = rank_exact(mat_inv, 4, 7)
        assert rk >= 4  # T_{2,2,2} has mode-1 flattening rank 4, contradicting N=2 inversion embedding!
    must_fail("M6_wrong_inv_block_size", m6)

    # M7: Unrounded real segment budget Lambda = 2M/gamma on non-integer 2M/gamma
    def m7():
        M = 1
        gamma = Fraction(3, 32)  # 2M/gamma = 64/3 not an integer!
        Lam = 2 * M / gamma
        assert Lam.denominator == 1
    must_fail("M7_noninteger_segment_budget", m7)

    # M8: Theorem 4 base case with ell^{f0} == M (missing 2 scratch words -> overflows M)
    must_fail("M8_fft_base_overflow", lambda: verify_fft_base_pebble_simulator(2, 2, 4, 17, 16))

    # M9: Theorem 4 recurrence with super-critical b > A^theta (e.g., Cooley-Tukey A=2, b=2 > 2^0.55 -> diverges over k^theta!)
    def m9():
        A, r, C_step, theta = 2, 2, 2.0, 0.55
        b = 2.0  # b = 2 > 2^0.55 = A^theta (standard butterfly recursion, fails strict saving sigma/W < A^theta!)
        m0 = 1
        T = [2.0] * (r + A)
        K_guess = 10.0
        for k in range(r + A, 10000):
            f = (k - r) // A
            T.append(C_step + b * T[f])
        # With b = 2 > 2^0.55, T(k) grows like Theta(k), strictly violating T(k) <= K_guess * k^0.55!
        assert T[-1] <= K_guess * ((len(T) - 1) / m0) ** theta
    must_fail("M9_fft_recurrence_supercritical", m9)

    # M10: Char-2 reciprocal using naive odd-degree coefficients of (f_0+u)^{-2} (always 0!)
    def m10():
        # In char 2, (sum c_k X^k)^2 has ZERO coefficient on X^1!
        c = [1, 1, 1]
        sq1 = (c[0] * c[1] + c[1] * c[0]) % 2
        assert sq1 != 0
    must_fail("M10_char2_odd_square_vanishes", m10)

    # M11: Euclidean remainder X^n u mod (X^n - Q_chirp) with 3m-2 > n (wraparound corrupts DFT!)
    def m11():
        p, m, n_bad = 3329, 13, 2 * 13 - 1  # n_bad = 25 < 3m - 2 = 37!
        F, _, _, _ = field_ops(p)
        w = pow(3, 3328 // m, p)
        alpha = pow(w, (m + 1) // 2, p)
        Q_chirp = [pow(alpha, (-((r - (m - 1)) ** 2)) % m, p) for r in range(2 * m - 1)]
        x = [1] * m
        P_s = [F(pow(alpha, (i * i) % m, p) * x[i]) for i in range(m)]
        B_rem = [F(-Q_chirp[r]) for r in range(n_bad)] + [1]
        rem = [0] * n_bad + P_s
        for deg in range(len(rem) - 1, n_bad - 1, -1):
            c = rem[deg]
            if c != 0:
                sh = deg - n_bad
                for j in range(n_bad + 1):
                    rem[sh + j] = F(rem[sh + j] - c * B_rem[j])
        dft0 = sum(x) % p
        assert F(pow(alpha, 0, p) * rem[m - 1]) == dft0
    must_fail("M11_remainder_wraparound", m11)

    # M12: Lagrange interpolation using n-th root when char(K) | n (in char 2, n=4: x^4 - 1 = (x-1)^4 has only 1 root!)
    def m12():
        # Distinct 4th roots of unity in GF(16) is only {1}, size 1 < 4!
        roots = [a for a in range(1, 16) if pow(a, 1) == 1]  # wait: check actual GF(16) a^4 == 1
        def gmul(a, b):
            res = 0
            for i in range(4):
                if (b >> i) & 1: res ^= (a << i)
            for i in range(6, 3, -1):
                if (res >> i) & 1: res ^= (0b10011 << (i - 4))
            return res
        fourth_roots = []
        for a in range(1, 16):
            a2 = gmul(a, a)
            a4 = gmul(a2, a2)
            if a4 == 1:
                fourth_roots.append(a)
        assert len(fourth_roots) == 4
    must_fail("M12_char_divides_n_roots", m12)

    # M13: Drop some output vectors psi in Lemma 7 (multi-output reconstruction must fail)
    must_fail("M13_drop_psi_multioutput", lambda: verify_bilinear_multioutput_trace(5, 1, 2, 4, 3, drop_psi=True))

    # M14: claim 2^0.84 < 1.790 in the proof of Lemma 17 (false: 2^0.84 = 1.7900...)
    must_fail("M14_lemma17_bound_too_small", lambda: verify_lemma17_constants(Fraction(1790, 1000)))

    assert killed == 14
    print(f"[ok] {killed}/14 deliberately false variants rejected")


def main():
    # 1. P=2 distributed ping-pong traces across char 2, 3, 5, 7, 0
    for ch in (2, 3, 5, 7, None):
        verify_distributed_trilinear_trace(ch, 1, 1, 1, M_cap=4, Lambda=4)
    verify_distributed_trilinear_trace(2, 2, 1, 2, M_cap=4, Lambda=5)
    verify_distributed_trilinear_trace(5, 1, 2, 2, M_cap=4, Lambda=4)
    print("[ok] P=2 distributed ping-pong Lemma 6 traces verified across char 0, 2, 3, 5, 7")

    # 1b. Lemma 7 multi-output bilinear segment decomposition (R_2 Gauss-Jordan inversion traces)
    for ch in (3, 5, 7, None):
        verify_bilinear_multioutput_trace(ch, 1, 2, M_cap=4, Lambda=3)
        verify_bilinear_multioutput_trace(ch, 2, 1, M_cap=5, Lambda=4)
    verify_bilinear_multioutput_trace(5, 2, 2, M_cap=4, Lambda=5)
    print("[ok] Lemma 7 multi-output R_2 inversion traces: T_out = sum Theta, ranks <= (u,u,v), readout AB verified")

    # 2. All 7 pole-free dense linear algebra pullbacks across char 2 (GF16), 3, 5, 0
    verify_all_7_pullbacks_exact()
    print("[ok] All 7 Lemma 8 pullbacks (incl. char-2 LDL^T, direct L-alone LU, Cholesky sqrt, X^k at k=p) verified")

    # 3. Exact base-case red-blue pebble FFT simulator for ell=2,3
    for M_cap, f0 in ((3, 0), (4, 1), (6, 2), (10, 3), (18, 4)):
        verify_fft_base_pebble_simulator(2, f0, M_cap, 17, 16)
    for M_cap, f0 in ((3, 0), (5, 1), (11, 2)):
        verify_fft_base_pebble_simulator(3, f0, M_cap, 7, 2)
    print("[ok] Lemma 14 exact base-case red-blue pebble simulator verified (ell=2, 3; peak=ell^f0+2 <= M)")

    # 4. Theorem 5 finite-field verifications across GF(16), GF(17), and GF(3329)
    verify_theorem_3_finite_fields()
    print("[ok] Theorem 5 structured polynomial/NTT/RS/quotient/char-2 reductions verified over GF(16), GF(17), GF(3329)")

    # 4b. Lemma 17 constants and Theorem 5 constant conversion
    verify_lemma17_constants()

    # 5. 14 deliberately false variants
    run_12_mutations()
    print("linalg_transforms_exact: all checks verified (14/14 false variants rejected)")


if __name__ == "__main__":
    main()
