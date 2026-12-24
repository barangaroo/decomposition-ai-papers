"""Computational result 6: the degree-8 identity holds at the 720 sample points with exact rational multipliers and
positive definite Gram blocks.

The identity (Section 4 of the paper), for x in R^16:
   P(x) = sum_r c_r sum_sigma g0(rho(sigma)x) (w_r . rho(sigma)x)^6  -  720 (x^T G0 x)^4
          - (1/D_f^2) sum_blocks sum_sigma F(rho(sigma)x)^T B F(rho(sigma)x),
with g0(x) = sum_{b,c} T3[0][b][c] x_b x_c and F = U m4(x) (integer quartics). The Gram blocks B are fixed at the stored
rationals except 28 free entries. The 692 multipliers c_r and the 28 free entries are the unknowns.

Steps:
  [I1] the C++ program evalpts (integer arithmetic only, overflow-checked) evaluates, at each point p_s, the integers
       n2 = p^T G0 p, Id_r = sum_sigma g0 (w_r.y)^6, the 28 free Gram sums and S0 (the fixed part of the Gram term).
  [I2] the 720 x 720 integer system P(p_s) = 0 is nonsingular and is solved exactly over Q (python-flint);
       A x = b is checked by exact multiplication.
  [I3] with the solved entries inserted, every Gram block passes exact LDL^T with all 413 pivots > 0.
Requires: python-flint, a C++17 compiler (clang++ or g++).
"""
from common import *   # noqa: F401,F403  (also refuses python -O)
import shutil, subprocess, time
import flint

THREADS = int(os.environ.get("EVAL_THREADS", "8"))
t0 = time.time()
cert = load_certificate()
st = json.load(open(os.path.join(OUT, "structure.json")))
U = load_U()

# [I1] integer evaluation
cxx = shutil.which("clang++") or shutil.which("g++") or shutil.which("c++")
assert cxx, "no C++ compiler found"
exe = os.path.join(OUT, "evalpts")
subprocess.run([cxx, "-O2", "-std=c++17", "-pthread", os.path.join(HERE, "evalpts.cpp"), "-o", exe], check=True)
inp, outp = os.path.join(OUT, "eval_in.txt"), os.path.join(OUT, "eval_out.txt")
with open(inp, "w") as f:
    f.write(f"{len(st['rho'])} {len(cert['points'])} {len(cert['W'])} {len(U)} {len(U[0])} {len(cert['block_sizes'])} {len(cert['free_positions'])} 16\n")
    for r in st["rho"]:
        f.write(" ".join(str(x) for row in r for x in row) + "\n")
    f.write(" ".join(str(x) for row in st["T3"][0] for x in row) + "\n")
    f.write(" ".join(str(x) for row in st["G0"] for x in row) + "\n")
    for p in cert["points"]:
        f.write(" ".join(map(str, p)) + "\n")
    for w in cert["W"]:
        f.write(" ".join(map(str, w)) + "\n")
    for row in U:
        f.write(" ".join(map(str, row)) + "\n")
    f.write(" ".join(map(str, cert["block_sizes"])) + "\n")
    f.write(" ".join(map(str, cert["B_round_num"])) + "\n")
    f.write(" ".join(map(str, cert["free_positions"])) + "\n")
r = subprocess.run([exe, inp, outp, str(THREADS)], capture_output=True, text=True)
assert r.returncode == 0, r.stderr
rows = sorted((l.split() for l in open(outp).read().strip().split("\n")), key=lambda x: int(x[0]))
NW, NPIV = len(cert["W"]), len(cert["free_positions"])
assert [int(x[0]) for x in rows] == list(range(720)) and all(len(x) == 3 + NW + NPIV for x in rows)
print(f"[I1] integer evaluation at {len(rows)} points x 720 group elements done (C++, {THREADS} threads)")

# [I2] exact solve
Df, DB = cert["D_f"], cert["D_B"]
msizes = cert["block_sizes"]
tri = [(b, r_, c_) for b, m in enumerate(msizes) for c_ in range(m) for r_ in range(c_ + 1)]
free = cert["free_positions"]
assert len(set(free)) == NPIV and len(tri) == len(cert["B_round_num"])
mult = [1 if tri[t][1] == tri[t][2] else 2 for t in free]
A = flint.fmpz_mat(720, NW + NPIV)
b = flint.fmpz_mat(720, 1)
for s, x in enumerate(rows):
    n2 = int(x[1]); Id = x[2:2 + NW]; Gp = x[2 + NW:2 + NW + NPIV]; S0 = int(x[-1])
    for j in range(NW):
        A[s, j] = Df*Df*DB*int(Id[j])
    for k in range(NPIV):
        A[s, NW + k] = -DB*mult[k]*int(Gp[k])
    b[s, 0] = Df*Df*DB*720*n2**4 + S0
det = A.det()
assert det != 0
X = flint.fmpq_mat(A).solve(flint.fmpq_mat(b))
assert flint.fmpq_mat(A)*X == flint.fmpq_mat(b)
c = [X[j, 0] for j in range(NW)]
beta = [X[NW + k, 0] for k in range(NPIV)]
print(f"[I2] the 720 x 720 system is nonsingular (determinant has {len(str(abs(det)))} decimal digits); exact solution checked by A x = b")
dc = max(abs(c[j] - flint.fmpq(cert["c_round_num"][j], cert["D_c"])) / abs(flint.fmpq(cert["c_round_num"][j], cert["D_c"])) for j in range(NW))
db = max(abs(beta[k] - flint.fmpq(cert["B_round_num"][free[k]], DB)) for k in range(NPIV))
print(f"     illustrative (not used in the proof): largest relative change of a multiplier vs the stored rounding below 1e-{len(str(int(1/dc)))-1}; largest change of a free Gram entry {float(db):.1e}")

# [I3] positivity
val = [flint.fmpq(v, DB) for v in cert["B_round_num"]]
for k, t in enumerate(free):
    val[t] = beta[k]
npiv, off = 0, 0
for bi, m in enumerate(msizes):
    M = [[None]*m for _ in range(m)]
    for t in range(off, off + m*(m + 1)//2):
        _, i, j = tri[t]
        M[i][j] = M[j][i] = val[t]
    off += m*(m + 1)//2
    for k in range(m):
        assert M[k][k] > 0, f"block {bi} pivot {k}"
        npiv += 1
        inv = 1/M[k][k]
        for i in range(k + 1, m):
            f = M[i][k]*inv
            if f != 0:
                for j in range(k + 1, m):
                    M[i][j] -= f*M[k][j]
assert npiv == 413
print(f"[I3] all {len(msizes)} Gram blocks are positive definite: {npiv}/413 exact LDL^T pivots > 0")
print(f"identity check passed: exact multipliers and positive definite Gram blocks exist ({time.time()-t0:.1f}s)")
