"""
ole_engine.py — Clean-Room Operator Loschmidt Echo (OLE) Parser, Trotter Builder,
Exact Cyclic Diagonal/CZ Cancellation Engine, Gate-0 Dense Unitary/Statevector Verifier,
and Multi-Path Tensor-Network Builder for F1 (IBM QAT Issue #256, 49x648 & 49x1296).
"""

from __future__ import annotations

import json
import math
import re
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
import opt_einsum as oe
import cotengra as ctg

import os

_HERE = Path(__file__).resolve().parent
# Circuit files: set F1_QAT_DIR to a folder holding the tracker QASM files (e.g. on Colab);
# default is the tracker clone inside the lab.
if os.environ.get("F1_QAT_DIR"):
    QAT_DIR = Path(os.environ["F1_QAT_DIR"])
else:
    QAT_DIR = _HERE.parents[2] / "01_LITERATURE/ai-lab-proofs/lab-repos/quantum-advantage-tracker/quantum-advantage-tracker.github.io/data/observable-estimations/circuit-models/operator_loschmidt_echo"
OUT_DIR = Path(os.environ.get("F1_OUT_DIR", str(_HERE)))


# ============================================================================
# 1. Exact OpenQASM 3.0 Gate Matrices & Parser
# ============================================================================

def eval_angle(expr: str) -> float:
    s = expr.strip().replace("pi", repr(math.pi))
    return float(eval(s, {"__builtins__": {}}, {}))


def gate_matrix_1q(name: str, theta: float) -> np.ndarray:
    """Exact OpenQASM 3.0 stdgates.inc 2x2 unitary in complex128."""
    if name == "rx":
        c = math.cos(0.5 * theta)
        s = math.sin(0.5 * theta)
        return np.array([[c, -1j * s], [-1j * s, c]], dtype=np.complex128)
    elif name == "ry":
        c = math.cos(0.5 * theta)
        s = math.sin(0.5 * theta)
        return np.array([[c, -s], [s, c]], dtype=np.complex128)
    elif name == "rz":
        e = np.exp(-0.5j * theta)
        return np.array([[e, 0.0], [0.0, np.conj(e)]], dtype=np.complex128)
    elif name in ("p", "u1"):
        return np.array([[1.0, 0.0], [0.0, np.exp(1j * theta)]], dtype=np.complex128)
    elif name == "s":
        return np.array([[1.0, 0.0], [0.0, 1j]], dtype=np.complex128)
    elif name == "sdg":
        return np.array([[1.0, 0.0], [0.0, -1j]], dtype=np.complex128)
    elif name == "t":
        return np.array([[1.0, 0.0], [0.0, np.exp(0.25j * math.pi)]], dtype=np.complex128)
    elif name == "tdg":
        return np.array([[1.0, 0.0], [0.0, np.exp(-0.25j * math.pi)]], dtype=np.complex128)
    elif name == "h":
        inv2 = 1.0 / math.sqrt(2.0)
        return np.array([[inv2, inv2], [inv2, -inv2]], dtype=np.complex128)
    elif name == "x":
        return np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    elif name == "y":
        return np.array([[0.0, -1j], [1j, 0.0]], dtype=np.complex128)
    elif name == "z":
        return np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    elif name == "sx":
        return 0.5 * np.array([[1.0 + 1j, 1.0 - 1j], [1.0 - 1j, 1.0 + 1j]], dtype=np.complex128)
    elif name == "sxdg":
        # Exact definition from QASM header: `gate sxdg q { s q; h q; s q; }`
        # Wait: in OpenQASM 3 stdgates.inc, `s` is diag(1, i), `h` is 1/sqrt(2)[[1,1],[1,-1]].
        # WAIT: check! Is `s; h; s;` equal to `(sx)^dag`?!
        # Let's check: sx = 1/2 [[1+i, 1-i], [1-i, 1+i]].
        # S @ H @ S = 1/sqrt(2) [[1, i], [i, -1]]? Wait:
        # [[1,0],[0,i]] @ [[1,1],[1,-1]] @ [[1,0],[0,i]] = [[1,0],[0,i]] @ [[1, i], [1, -i]] = [[1, i], [i, 1]] * (1/sqrt(2))!
        # Check (1/sqrt(2))[[1, i], [i, 1]] @ sx:
        # = 1/(2*sqrt(2)) [[1+i + i(1-i), 1-i + i(1+i)], ...] = 1/(2*sqrt(2)) [[2+2i, 0], [0, 2+2i]] = exp(i*pi/4) * I_2!!
        # YES!! S @ H @ S == exp(i*pi/4) * sx^dag! Both differ ONLY by global phase exp(i*pi/4), which cancels in W^dag O W O!
        S = np.array([[1.0, 0.0], [0.0, 1j]], dtype=np.complex128)
        H = (1.0 / math.sqrt(2.0)) * np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128)
        return S @ H @ S
    elif name == "id":
        return np.eye(2, dtype=np.complex128)
    else:
        raise ValueError(f"Unknown 1Q gate: {name}")


def parse_qasm3_blocks(path: Path) -> Tuple[List[Tuple], List[List[Tuple]]]:
    """Parse OpenQASM 3.0 file into list of gates and barrier-separated blocks.
    Gate format: ('1q', name, theta, q, mat2x2) or ('cz', q1, q2)."""
    gates = []
    blocks = []
    cur = []
    in_def = False

    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("//") or line.startswith("OPENQASM") or line.startswith("include") or line.startswith("qubit"):
            continue
        if line.startswith("gate "):
            in_def = ("}" not in line)
            continue
        if in_def:
            if "}" in line:
                in_def = False
            continue
        if line.startswith("barrier"):
            if cur:
                blocks.append(cur)
                cur = []
            continue

        m_rot = re.match(r"^([a-zA-Z0-9_]+)\(([^)]+)\)\s+q\[(\d+)\];$", line)
        if m_rot:
            gname, ang_s, qs = m_rot.groups()
            th = eval_angle(ang_s)
            q = int(qs)
            g = ("1q", gname, th, q, gate_matrix_1q(gname, th))
            gates.append(g)
            cur.append(g)
            continue

        m_1q = re.match(r"^([a-zA-Z0-9_]+)\s+q\[(\d+)\];$", line)
        if m_1q:
            gname, qs = m_1q.groups()
            q = int(qs)
            g = ("1q", gname, 0.0, q, gate_matrix_1q(gname, 0.0))
            gates.append(g)
            cur.append(g)
            continue

        m_cz = re.match(r"^cz\s+q\[(\d+)\],\s*q\[(\d+)\];$", line)
        if m_cz:
            q1, q2 = int(m_cz.group(1)), int(m_cz.group(2))
            g = ("cz", min(q1, q2), max(q1, q2))
            gates.append(g)
            cur.append(g)
            continue

        raise ValueError(f"Unrecognized QASM line: {line}")

    if cur:
        blocks.append(cur)
    return gates, blocks


def get_active_qubits(gates: Sequence[Tuple]) -> List[int]:
    s = set()
    for g in gates:
        if g[0] == "1q":
            s.add(g[3])
        else:
            s.add(g[1]); s.add(g[2])
    return sorted(s)


def extract_trotter_model(p3: Path = None, p6: Path = None) -> Dict:
    """Verify exact Trotter decomposition across L=3 and L=6 so L=1..6 are synthesized identically."""
    if p3 is None:
        p3 = QAT_DIR / "49Q_OLE_circuit_L_3_b_0.25_delta0.15.qasm"
    if p6 is None:
        p6 = QAT_DIR / "49Q_OLE_circuit_L_6_b_0.25_delta0.15.qasm"
    g3, b3 = parse_qasm3_blocks(p3)
    g6, b6 = parse_qasm3_blocks(p6)
    q3 = get_active_qubits(g3)
    q6 = get_active_qubits(g6)
    assert q3 == q6 and len(q3) == 49, f"Expected 49 active qubits, got {len(q3)}"
    assert len(g3) == 4756 and len(b3) == 73, f"L=3 mismatch: {len(g3)} gates, {len(b3)} blocks"
    assert len(b6) == 145, f"L=6 mismatch: {len(b6)} blocks"

    def blocks_equal(bl_a, bl_b) -> bool:
        if len(bl_a) != len(bl_b):
            return False
        for x, y in zip(bl_a, bl_b):
            if len(x) != len(y):
                return False
            for gx, gy in zip(x, y):
                if gx[0] != gy[0]:
                    return False
                if gx[0] == "cz":
                    if (gx[1], gx[2]) != (gy[1], gy[2]):
                        return False
                else:
                    if gx[3] != gy[3] or not np.allclose(gx[4], gy[4], atol=1e-13):
                        return False
        return True

    def synth_blocks(L: int) -> List[List[Tuple]]:
        assert L >= 1
        return (
            [b3[0]]
            + b3[1:6]
            + b3[6:12] * (L - 1)
            + [b3[18]]
            + b3[19:24]
            + b3[24:30] * (L - 1)
            + [b3[36]]
            + b3[37:42]
            + b3[42:48] * (L - 1)
            + [b3[54]]
            + b3[55:60]
            + b3[60:66] * (L - 1)
            + [b3[72]]
        )

    assert blocks_equal(synth_blocks(3), b3), "Synthesized L=3 blocks do NOT match QASM L=3 file!"
    assert blocks_equal(synth_blocks(6), b6), "Synthesized L=6 blocks do NOT match QASM L=6 file!"

    return {
        "qubits": q3,
        "g3": g3,
        "g6": g6,
        "b3": b3,
        "synth_gates": lambda L: [g for blk in synth_blocks(L) for g in blk],
    }


# ============================================================================
# 2. Cyclic Echo Construction & Exact Algebraic Simplification
# ============================================================================

def dagger_circuit(gates_W: Sequence[Tuple]) -> List[Tuple]:
    out = []
    for g in reversed(gates_W):
        if g[0] == "cz":
            out.append(g)
        else:
            _, gname, th, q, mat = g
            out.append(("1q", gname + "_dg", -th, q, mat.conj().T))
    return out


def build_echo_circuit(gates_W: Sequence[Tuple], obs_z_qubits: Sequence[int]) -> List[Tuple]:
    Z_mat = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    obs_gates = [("1q", "z_obs", 0.0, q, Z_mat) for q in obs_z_qubits]
    gates_W_dag = dagger_circuit(gates_W)
    return list(gates_W) + obs_gates + gates_W_dag + obs_gates


def is_diag_2x2(M: np.ndarray, tol: float = 1e-13) -> bool:
    return (abs(M[0, 1]) + abs(M[1, 0])) <= tol


def is_scalar_id_2x2(M: np.ndarray, tol: float = 1e-13) -> Tuple[bool, complex]:
    """Check if M == c * I_2 (including global phase c!), returning (True, c) if so!"""
    if abs(M[0, 1]) + abs(M[1, 0]) > tol:
        return False, 1.0 + 0.0j
    if abs(M[0, 0] - M[1, 1]) > tol:
        return False, 1.0 + 0.0j
    return True, 0.5 * (M[0, 0] + M[1, 1])


def simplify_cyclic_echo(gates_echo: Sequence[Tuple], active_qubits: Sequence[int]) -> Tuple[List[List], complex, Dict]:
    """Exact algebraic simplification of (1 / 2^n) Tr(C_echo) exploiting:
      1) Consecutive 1Q unitary fusion (including cyclic wrap-around across Tr) + global scalar extraction (c * I_2)
      2) Commuting diagonal epoch cancellation (CZ^2 = I_4 across arbitrary intervening diagonal 1Q & other-pair CZs)
      3) Analytic trace-out of completely decoupled wires!"""
    q_set = sorted(active_qubits)
    ops = []
    for g in gates_echo:
        if g[0] == "cz":
            ops.append(["cz", g[1], g[2]])
        else:
            ops.append(["1q", g[3], g[4].copy()])

    init_n_cz = sum(1 for op in ops if op[0] == "cz")
    init_n_1q = sum(1 for op in ops if op[0] == "1q")
    scalar_pref = 1.0 + 0.0j
    rounds = 0

    while True:
        rounds += 1
        changed = False

        # Pass 1: Fuse adjacent 1Q gates on each wire + cyclic wrap!
        alive = [True] * len(ops)
        last_on_q: Dict[int, int] = {}
        first_on_q: Dict[int, int] = {}

        for idx, op in enumerate(ops):
            if op[0] == "1q":
                q = op[1]
                if q not in first_on_q:
                    first_on_q[q] = idx
                if q in last_on_q and ops[last_on_q[q]][0] == "1q":
                    pidx = last_on_q[q]
                    ops[pidx][2] = op[2] @ ops[pidx][2]
                    alive[idx] = False
                    changed = True
                else:
                    last_on_q[q] = idx
            else:
                _, u, v = op
                if u not in first_on_q: first_on_q[u] = idx
                if v not in first_on_q: first_on_q[v] = idx
                last_on_q[u] = idx
                last_on_q[v] = idx

        for q, f_idx in list(first_on_q.items()):
            l_idx = last_on_q[q]
            if f_idx != l_idx and alive[f_idx] and alive[l_idx] and ops[f_idx][0] == "1q" and ops[l_idx][0] == "1q":
                ops[f_idx][2] = ops[f_idx][2] @ ops[l_idx][2]
                alive[l_idx] = False
                changed = True

        new_ops = []
        for idx, op in enumerate(ops):
            if not alive[idx]:
                continue
            if op[0] == "1q":
                is_sc, sc = is_scalar_id_2x2(op[2])
                if is_sc:
                    scalar_pref *= sc
                    changed = True
                    continue
            new_ops.append(op)
        ops = new_ops

        # Pass 2: Commuting diagonal epoch CZ^2 = I_4 cancellation!
        nd_counts: Dict[int, int] = {q: 0 for q in q_set}
        for op in ops:
            if op[0] == "1q" and not is_diag_2x2(op[2]):
                nd_counts[op[1]] += 1

        cur_ep: Dict[int, int] = {q: 0 for q in q_set}
        seen_nd: Dict[int, int] = {q: 0 for q in q_set}
        cz_buckets: Dict[Tuple[int, int, int, int], List[int]] = {}

        for idx, op in enumerate(ops):
            if op[0] == "1q":
                q = op[1]
                if not is_diag_2x2(op[2]):
                    seen_nd[q] += 1
                    cur_ep[q] = 0 if seen_nd[q] == nd_counts[q] else seen_nd[q]
            else:
                _, u, v = op
                cz_buckets.setdefault((u, v, cur_ep[u], cur_ep[v]), []).append(idx)

        kill_cz = set()
        for idxs in cz_buckets.values():
            npairs = len(idxs) // 2
            if npairs > 0:
                changed = True
                for k in range(2 * npairs):
                    kill_cz.add(idxs[k])
        if kill_cz:
            ops = [op for idx, op in enumerate(ops) if idx not in kill_cz]

        # Fuse diagonal 1Q gates in the same epoch on wire q!
        cur_ep = {q: 0 for q in q_set}
        seen_nd = {q: 0 for q in q_set}
        diag_owner: Dict[Tuple[int, int], int] = {}
        alive2 = [True] * len(ops)
        for idx, op in enumerate(ops):
            if op[0] == "1q":
                q = op[1]
                if is_diag_2x2(op[2]):
                    ek = (q, cur_ep[q])
                    if ek in diag_owner:
                        oidx = diag_owner[ek]
                        ops[oidx][2] = op[2] @ ops[oidx][2]
                        alive2[idx] = False
                        changed = True
                    else:
                        diag_owner[ek] = idx
                else:
                    seen_nd[q] += 1
                    cur_ep[q] = 0 if seen_nd[q] == nd_counts[q] else seen_nd[q]

        ops2 = []
        for idx, op in enumerate(ops):
            if not alive2[idx]:
                continue
            if op[0] == "1q":
                is_sc, sc = is_scalar_id_2x2(op[2])
                if is_sc:
                    scalar_pref *= sc
                    changed = True
                    continue
            ops2.append(op)
        ops = ops2

        if not changed:
            break

    # Trace out decoupled wires (0 surviving CZs on wire q)
    op_q: Dict[int, List[int]] = {q: [] for q in q_set}
    cz_q: set = set()
    for idx, op in enumerate(ops):
        if op[0] == "1q":
            op_q[op[1]].append(idx)
        else:
            cz_q.add(op[1]); cz_q.add(op[2])

    kill_dec = set()
    active_after = []
    for q in q_set:
        if q not in cz_q:
            M_tot = np.eye(2, dtype=np.complex128)
            for idx in op_q[q]:
                M_tot = ops[idx][2] @ M_tot
                kill_dec.add(idx)
            scalar_pref *= 0.5 * (M_tot[0, 0] + M_tot[1, 1])
        else:
            active_after.append(q)

    ops = [op for idx, op in enumerate(ops) if idx not in kill_dec]
    scalar_pref *= (0.5 ** len(active_after))

    stats = {
        "rounds": rounds,
        "init_qubits": len(q_set),
        "active_qubits_after": len(active_after),
        "init_cz": init_n_cz,
        "final_cz": sum(1 for op in ops if op[0] == "cz"),
        "init_1q": init_n_1q,
        "final_1q_nondiag": sum(1 for op in ops if op[0] == "1q" and not is_diag_2x2(op[2])),
        "final_1q_diag": sum(1 for op in ops if op[0] == "1q" and is_diag_2x2(op[2])),
    }
    return ops, scalar_pref, stats


# ============================================================================
# 3. Exact Hypergraph Tensor Network Construction
# ============================================================================

def build_hypergraph_tn(ops: Sequence[List], dtype=np.complex128) -> Tuple[List[np.ndarray], List[Tuple[int, ...]], int]:
    """Convert simplified cyclic `ops` into a compact hypergraph tensor network:
      - Only non-diagonal 1Q gates increment a wire's binary index variable!
      - Diagonal 1Q gates accumulate into 1-index weight vectors on the current wire index,
        then get absorbed into an incident tensor so zero 1D tensors remain.
      - CZ gates contribute 2x2 Hadamard-sign matrices [[1,1],[1,-1]] on (idx_u, idx_v),
        and multiple 2x2 tensors on the exact same unordered index pair {a, b} are fused elementwise!
    Returns (tensors, inputs_int_tuples, num_indices)."""
    if not ops:
        return [], [], 0

    qs = sorted({op[1] for op in ops if op[0] == "1q"} | {op[1] for op in ops if op[0] == "cz"} | {op[2] for op in ops if op[0] == "cz"})
    nd_counts = {q: 0 for q in qs}
    for op in ops:
        if op[0] == "1q" and not is_diag_2x2(op[2]):
            nd_counts[op[1]] += 1

    # Allocate index IDs per wire q: max(nd_counts[q], 1) indices!
    wire_indices: Dict[int, List[int]] = {}
    next_id = 0
    for q in qs:
        cnt = max(nd_counts[q], 1)
        wire_indices[q] = list(range(next_id, next_id + cnt))
        next_id += cnt
    num_indices = next_id

    diag_weights = np.ones((num_indices, 2), dtype=np.complex128)
    pair_tensors: Dict[Tuple[int, int], np.ndarray] = {}  # canonical (i < j) -> 2x2 complex128

    def add_2x2_tensor(i_a: int, i_b: int, mat: np.ndarray):
        if i_a == i_b:
            diag_weights[i_a] *= np.diag(mat)
            return
        if i_a < i_b:
            key = (i_a, i_b)
            m_use = mat
        else:
            key = (i_b, i_a)
            m_use = mat.T
        if key in pair_tensors:
            pair_tensors[key] = pair_tensors[key] * m_use
        else:
            pair_tensors[key] = m_use.copy()

    CZ_2x2 = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128)
    seen_nd = {q: 0 for q in qs}
    cur_pos = {q: 0 for q in qs}

    for op in ops:
        if op[0] == "1q":
            _, q, M = op
            idx_in = wire_indices[q][cur_pos[q]]
            if is_diag_2x2(M):
                diag_weights[idx_in, 0] *= M[0, 0]
                diag_weights[idx_in, 1] *= M[1, 1]
            else:
                seen_nd[q] += 1
                next_pos = 0 if seen_nd[q] == nd_counts[q] else seen_nd[q]
                idx_out = wire_indices[q][next_pos]
                # M[out, in] has indices (idx_out, idx_in)
                add_2x2_tensor(idx_out, idx_in, M)
                cur_pos[q] = next_pos
        else:
            _, u, v = op
            iu = wire_indices[u][cur_pos[u]]
            iv = wire_indices[v][cur_pos[v]]
            add_2x2_tensor(iu, iv, CZ_2x2)

    # Absorb 1-index diag_weights[idx] into the first 2x2 tensor touching idx!
    absorbed = [False] * num_indices
    tensors = []
    inputs = []
    for (ia, ib), M in sorted(pair_tensors.items()):
        M_cur = M.copy()
        if not absorbed[ia]:
            M_cur = M_cur * diag_weights[ia, :, None]
            absorbed[ia] = True
        if not absorbed[ib]:
            M_cur = M_cur * diag_weights[ib, None, :]
            absorbed[ib] = True
        tensors.append(M_cur.astype(dtype))
        inputs.append((ia, ib))

    for idx in range(num_indices):
        if not absorbed[idx]:
            tensors.append(diag_weights[idx].astype(dtype))
            inputs.append((idx,))

    return tensors, inputs, num_indices


# ============================================================================
# 4. Gate-0 Dense Statevector Verifier (<= 18 qubits, exact matrix/SV evolution)
# ============================================================================

def apply_gates_statevector_batch(gates: Sequence[Tuple], qs: Sequence[int], psi_in: np.ndarray) -> np.ndarray:
    """Fast zero-moveaxis dense statevector evolution on shape (2^n, batch) in complex128."""
    n = len(qs)
    q_to_ax = {q: i for i, q in enumerate(qs)}
    batch = psi_in.shape[1]
    psi = psi_in.copy()
    for g in gates:
        if g[0] == "1q":
            ax = q_to_ax[g[3]]
            M = g[4]
            v = psi.reshape((1 << ax, 2, (1 << (n - 1 - ax)) * batch))
            p0 = v[:, 0, :].copy()
            p1 = v[:, 1, :]
            v[:, 0, :] = M[0, 0] * p0 + M[0, 1] * p1
            v[:, 1, :] = M[1, 0] * p0 + M[1, 1] * p1
        else:
            ax1, ax2 = q_to_ax[g[1]], q_to_ax[g[2]]
            if ax1 > ax2:
                ax1, ax2 = ax2, ax1
            v = psi.reshape((1 << ax1, 2, 1 << (ax2 - ax1 - 1), 2, (1 << (n - 1 - ax2)) * batch))
            v[:, 1, :, 1, :] *= -1.0
    return psi


def exact_dense_ole(gates_W: Sequence[Tuple], active_qubits: Sequence[int], obs_z_qubits: Sequence[int]) -> float:
    """Exact Gate-0 reference via dense statevector evolution of W on ALL 2^n basis states:
      f_delta(O) = 2^{-n} sum_{a=0}^{2^n-1} sigma_a * <a | W^dag O W | a>
    (zero truncation, in-place stride indexing)."""
    qs = sorted(active_qubits)
    n = len(qs)
    assert n <= 13, f"Exact all-2^n trace expects n <= 13, got {n}"
    q_to_ax = {q: i for i, q in enumerate(qs)}
    dim = 1 << n

    W_mat = apply_gates_statevector_batch(gates_W, qs, np.eye(dim, dtype=np.complex128))
    z_idx = np.arange(dim, dtype=np.int64)
    sigma = np.ones(dim, dtype=np.float64)
    for oq in obs_z_qubits:
        if oq in q_to_ax:
            bit_pos = n - 1 - q_to_ax[oq]
            sigma *= np.where(((z_idx >> bit_pos) & 1) == 1, -1.0, 1.0)

    prob = np.abs(W_mat) ** 2
    return float((sigma @ prob @ sigma) / float(dim))


def exact_statevector_echo_16q(gates_echo: Sequence[Tuple], active_qubits: Sequence[int], basis_states: Sequence[int]) -> np.ndarray:
    """Exact 16-qubit full-statevector evolution <z | C_echo | z> on `2^16 = 65,536` amplitudes!"""
    qs = sorted(active_qubits)
    n = len(qs)
    dim = 1 << n
    k = len(basis_states)
    psi0 = np.zeros((dim, k), dtype=np.complex128)
    for j, z in enumerate(basis_states):
        psi0[z, j] = 1.0
    psi_f = apply_gates_statevector_batch(gates_echo, qs, psi0)
    return np.array([psi_f[z, j] for j, z in enumerate(basis_states)], dtype=np.complex128)


def extract_connected_subcircuit(gates_W: Sequence[Tuple], seed_qubits: Sequence[int], target_n: int) -> Tuple[List[Tuple], List[int]]:
    """Extract a connected `target_n`-qubit sub-lattice around `seed_qubits` from the real OLE circuit,
    retaining ALL gates supported inside that `target_n`-qubit subset!"""
    adj: Dict[int, set] = {}
    for g in gates_W:
        if g[0] == "cz":
            adj.setdefault(g[1], set()).add(g[2])
            adj.setdefault(g[2], set()).add(g[1])
    chosen = []
    seen = set()
    q_bfs = deque(seed_qubits)
    for sq in seed_qubits:
        seen.add(sq)
    while q_bfs and len(chosen) < target_n:
        u = q_bfs.popleft()
        chosen.append(u)
        for v in sorted(adj.get(u, [])):
            if v not in seen:
                seen.add(v)
                q_bfs.append(v)
    cset = set(chosen)
    sub_gates = [
        g for g in gates_W
        if (g[0] == "1q" and g[3] in cset) or (g[0] == "cz" and g[1] in cset and g[2] in cset)
    ]
    return sub_gates, sorted(chosen)


def contract_tn_cotengra(
    tensors: List[np.ndarray],
    inputs: List[Tuple[int, ...]],
    scalar_pref: complex,
    target_size: int = 1 << 23,
    max_repeats: int = 32,
    seed: int = 42,
    minimize_what: str = "flops",
) -> Tuple[complex, Dict, object]:
    """Search contraction tree with cotengra HyperOptimizer / Greedy and contract!"""
    if not tensors:
        return scalar_pref, {
            "flops": 0,
            "log2_flops": 0.0,
            "max_size": 1,
            "log2_max_size": 0.0,
            "num_slices": 1,
            "sliced_inds": [],
            "contraction_sec": 0.0,
        }, None

    # Map integer index IDs to opt_einsum symbols
    sym_inputs = [tuple(oe.get_symbol(i) for i in inp) for inp in inputs]
    size_dict = {oe.get_symbol(i): 2 for inp in inputs for i in inp}

    opt = ctg.HyperOptimizer(
        methods=["greedy", "labels"],
        max_repeats=max_repeats,
        progbar=False,
        parallel=False,
        seed=seed,
        minimize=minimize_what,
    )
    tree = opt.search(sym_inputs, (), size_dict)
    if tree.max_size() > target_size:
        tree.slice_(target_size=target_size)
    t0 = time.perf_counter()
    raw_val = tree.contract(tensors)
    dt = time.perf_counter() - t0
    val = scalar_pref * complex(np.asarray(raw_val).item())
    info = {
        "flops": int(tree.total_flops()),
        "log2_flops": math.log2(max(float(tree.total_flops()), 1.0)),
        "max_size": int(tree.max_size()),
        "log2_max_size": math.log2(max(float(tree.max_size()), 1.0)),
        "num_slices": int(tree.nslices),
        "sliced_inds": list(tree.sliced_inds),
        "contraction_sec": dt,
    }
    return val, info, tree


def run_smoke_and_profile():
    t0 = time.perf_counter()
    model = extract_trotter_model()
    obs = [52, 59, 72]
    print("=== 1. TROTTER MODEL VERIFIED: L=3 (4756 gates, 49 qubits) & L=6 (9292 gates, 49 qubits) MATCH EXACTLY! ===", flush=True)

    # Gate-0 tests on 10Q & 12Q connected sub-circuits around q=52 (nontrivial f_SV != 1!) + 16Q full-statevector!
    print("\n=== 2. GATE-0 EXACT FULL-STATEVECTOR TESTS (10Q, 12Q & 16Q sub-circuits of L=3) ===", flush=True)
    for seed_qs, n_sub, label in [([52], 10, "10Q single-cone q52"), ([52], 12, "12Q single-cone q52"), (obs, 12, "12Q 3-obs subset")]:
        sub_W, sub_qs = extract_connected_subcircuit(model["g3"], seed_qs, n_sub)
        obs_sub = [q for q in obs if q in sub_qs]
        f_sv = exact_dense_ole(sub_W, sub_qs, obs_sub)
        echo_raw = build_echo_circuit(sub_W, obs_sub)
        t_un, i_un, _ = build_hypergraph_tn([["cz", g[1], g[2]] if g[0] == "cz" else ["1q", g[3], g[4]] for g in echo_raw])
        v_un, _, _ = contract_tn_cotengra(t_un, i_un, 0.5 ** len(sub_qs), max_repeats=8, seed=1)
        ops_s, sc_s, st_s = simplify_cyclic_echo(echo_raw, sub_qs)
        t_s, i_s, _ = build_hypergraph_tn(ops_s)
        v_s, _, _ = contract_tn_cotengra(t_s, i_s, sc_s, max_repeats=8, seed=2)
        err_un = abs(v_un - f_sv)
        err_s = abs(v_s - f_sv)
        print(f"  [{label}, {len(sub_W)} gates -> {st_s['final_cz']} CZs after simplify] "
              f"f_SV = {f_sv:.15f} | err_unsimplified = {err_un:.3e} | err_simplified = {err_s:.3e}", flush=True)
        assert err_un < 1e-13 and err_s < 1e-13

    # 16-qubit full statevector test (<z | W^dag O W O | z> == Tr(|z><z| W^dag O W O)):
    sub16_W, sub16_qs = extract_connected_subcircuit(model["g3"], obs, 16)
    echo16 = build_echo_circuit(sub16_W, [q for q in obs if q in sub16_qs])
    test_zs = [0, 0b0101010101010101, 0b1100101011110001, 65535]
    sv16_amps = exact_statevector_echo_16q(echo16, sub16_qs, test_zs)
    max_err16 = 0.0
    for idx_z, z_val in enumerate(test_zs):
        proj_gates = []
        for bit_i, q in enumerate(sub16_qs):
            bit = (z_val >> (15 - bit_i)) & 1
            P_mat = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=np.complex128) if bit == 0 else np.array([[0.0, 0.0], [0.0, 1.0]], dtype=np.complex128)
            proj_gates.append(("1q", "proj", 0.0, q, P_mat))
        ops16, sc16, _ = simplify_cyclic_echo(echo16 + proj_gates, sub16_qs)
        t16, i16, _ = build_hypergraph_tn(ops16)
        v16, _, _ = contract_tn_cotengra(t16, i16, sc16 * (2.0 ** 16), max_repeats=8, seed=3 + idx_z)
        max_err16 = max(max_err16, abs(v16 - sv16_amps[idx_z]))
    print(f"  [16Q full-statevector (dim=65,536) on 4 basis states, {len(sub16_W)} gates] max |TN_simplified - SV| = {max_err16:.3e}", flush=True)
    assert max_err16 < 1e-13

    # Simplify & profile L = 1, 2, 3, 4, 6 on full 49 qubits!
    print("\n=== 3. FULL 49-QUBIT SIMPLIFICATION & CONTRACTION PROFILE (L = 1, 2, 3, 4, 6) ===", flush=True)
    for L in [1, 2, 3, 4, 6]:
        g_W = model["g3"] if L == 3 else (model["g6"] if L == 6 else model["synth_gates"](L))
        echo = build_echo_circuit(g_W, obs)
        ops_s, sc_s, st_s = simplify_cyclic_echo(echo, model["qubits"])
        tensors, inputs, n_idx = build_hypergraph_tn(ops_s, dtype=np.complex128)
        print(f"  L={L}: W_gates={len(g_W):4d} | echo_CZ: {st_s['init_cz']:4d} -> {st_s['final_cz']:4d} | "
              f"active_q: 49 -> {st_s['active_qubits_after']:2d} | TN tensors={len(tensors):4d}, indices={n_idx:4d}", flush=True)

        if L <= 3:
            val, info, _ = contract_tn_cotengra(tensors, inputs, sc_s, target_size=1 << 23, max_repeats=24, seed=10 + L)
            print(f"    -> CONTRACTED L={L}: Re(f) = {val.real:.15f}, Im(f) = {val.imag:.3e} "
                  f"[2^{info['log2_flops']:.2f} flops, {info['num_slices']} slices, max_sz=2^{info['log2_max_size']:.1f}, {info['contraction_sec']:.2f}s]", flush=True)
        else:
            # Tree search ONLY (do NOT contract 2^60+ flops!)
            sym_in = [tuple(oe.get_symbol(i) for i in inp) for inp in inputs]
            sz_d = {oe.get_symbol(i): 2 for inp in inputs for i in inp}
            opt_u = ctg.HyperOptimizer(methods=["greedy", "labels"], max_repeats=64, progbar=False, parallel=False, seed=42, minimize="size")
            tree_tw = opt_u.search(sym_in, (), sz_d)
            opt_s = ctg.HyperOptimizer(methods=["greedy", "labels"], max_repeats=64, progbar=False, parallel=False, seed=42, minimize="flops")
            tree_sl = opt_s.search(sym_in, (), sz_d)
            if tree_sl.max_size() > (1 << 28):
                tree_sl.slice_(target_size=1 << 28)
            print(f"    -> TREE PROFILE L={L}: unsliced treewidth_max_rank = log2(max_size) = {math.log2(float(tree_tw.max_size())):.1f}, "
                  f"unsliced flops = 2^{math.log2(float(tree_tw.total_flops())):.2f} | "
                  f"sliced (<=2^28 elem = 4GB c128): flops = 2^{math.log2(float(tree_sl.total_flops())):.2f}, slices = 2^{math.log2(max(float(tree_sl.nslices),1.0)):.1f}", flush=True)


if __name__ == "__main__":
    run_smoke_and_profile()
