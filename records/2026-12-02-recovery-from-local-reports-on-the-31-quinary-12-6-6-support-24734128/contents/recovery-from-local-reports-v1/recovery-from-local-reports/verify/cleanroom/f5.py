"""Clean-room F5 helpers (written by the gate referee; no code from the source verifiers)."""
import json, itertools
from pathlib import Path
import numpy as np

DATA = Path(__file__).resolve().parents[2]/'data'   # package data/ folder
CLASSES = DATA/'classes.json'
PHASES = DATA/'quadratic_phases.json'
P = 5
INV = {1: 1, 2: 3, 3: 2, 4: 4}

def load_codes():
    d = json.loads(CLASSES.read_text())
    return [(c['name'], np.array(c['G'], dtype=np.int64) % P, c) for c in d['classes']]

def load_phases():
    return json.loads(PHASES.read_text())

def rref(M):
    """Row-reduce mod 5; return (R, pivots)."""
    A = np.array(M, dtype=np.int64) % P
    r = 0; piv = []
    rows, cols = A.shape
    for c in range(cols):
        nz = [i for i in range(r, rows) if A[i, c]]
        if not nz: continue
        i = nz[0]
        A[[r, i]] = A[[i, r]]
        A[r] = (A[r] * INV[int(A[r, c])]) % P
        for j in range(rows):
            if j != r and A[j, c]:
                A[j] = (A[j] - A[j, c] * A[r]) % P
        piv.append(c); r += 1
        if r == rows: break
    return A[:r], piv

def rank(M):
    M = np.asarray(M)
    if M.size == 0: return 0
    return len(rref(M)[1])

def nullspace(M):
    """Basis (rows) of {x : M x = 0} mod 5."""
    M = np.array(M, dtype=np.int64) % P
    R, piv = rref(M)
    n = M.shape[1]
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = np.zeros(n, dtype=np.int64); x[f] = 1
        for i, pc in enumerate(piv):
            x[pc] = (-R[i, f]) % P
        basis.append(x)
    return np.array(basis, dtype=np.int64).reshape(len(basis), n)

MSG = np.array(list(itertools.product(range(P), repeat=6)), dtype=np.int64)  # 15625 x 6

def codewords(G):
    return (MSG @ G) % P

def span_words(B):
    """All vectors in the row span of B (k x n), as an array."""
    k = B.shape[0]
    coeff = np.array(list(itertools.product(range(P), repeat=k)), dtype=np.int64)
    return (coeff @ B) % P

def proj_normalize(v):
    v = np.array(v) % P
    nz = np.nonzero(v)[0]
    return tuple((v * INV[int(v[nz[0]])]) % P)

def quad(q, U):
    """Q(u) = sum_{i<=j} q_ij u_i u_j for rows u of U; q in row-major upper-triangular order."""
    out = np.zeros(U.shape[0], dtype=np.int64); t = 0
    for i in range(6):
        for j in range(i, 6):
            out += q[t] * U[:, i] * U[:, j]; t += 1
    return out % P
