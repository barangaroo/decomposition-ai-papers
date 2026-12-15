"""Build a verify_fib.py certificate from a 10D fibration candidate (untrusted helper).

Uses numpy/scipy only to FIND separation multipliers; verify_fib.py re-checks everything
exactly. Shares no code with highd_exact_verify.py.

    python export_fib_cert.py CANDIDATE.json OUT.json
"""
import json
import sys
from fractions import Fraction as F
from pathlib import Path

import numpy as np
from scipy.optimize import linprog, minimize

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "verify"))
from verify_fib import gram, matvec, short_vectors  # exact enumeration (stdlib)

cand = json.loads(Path(sys.argv[1]).read_text())
L = [[F(x) for x in r] for r in cand["L"]]
S = [[int(x) for x in r] for r in cand["sublattice"]]
k = int(cand["meta"]["k"])
d = 10
Lf = np.array([[float(x) for x in r] for r in L])

# candidate supporting vectors: all lattice vectors with |v|^2 <= 1 (Voronoi-relevant vectors
# have |v| <= 2R = D < 1, so this contains them; any lattice vector is valid in a certificate)
V = short_vectors(gram(L), 1)
Vf = np.array([Lf @ np.array(v, float) for v in V])
bf = np.einsum("ij,ij->i", Vf, Vf)                # 2V = {y : y . v <= |v|^2}
print(f"supporting lattice vectors: {len(V)}", flush=True)

LS = [[sum(L[i][m] * S[m][j] for m in range(d)) for j in range(d)] for i in range(d)]
ys = short_vectors(gram(LS), 4)
print(f"same-color vectors with |s|^2 <= 4: {len(ys)}", flush=True)

seps, worst = [], None
for y in ys:
    z = matvec(S, y)
    sf = Lf @ np.array(z, float)
    res = minimize(lambda p: np.sum((sf - p) ** 2), np.zeros(d), jac=lambda p: -2 * (sf - p),
                   constraints={"type": "ineq", "fun": lambda p: bf - Vf @ p, "jac": lambda p: -Vf},
                   method="SLSQP", options={"maxiter": 2000, "ftol": 1e-15})
    g = sf - res.x
    lp = linprog(bf, A_eq=Vf.T, b_eq=g, bounds=(0, None), method="highs")
    if lp.status != 0:
        sys.exit(f"LP failed for z={z}: {lp.message}")
    terms = [{"v": V[i], "lam": str(F(float(lam)).limit_denominator(10 ** 12))}
             for i, lam in enumerate(lp.x) if lam > 1e-14]
    gap = sf @ g - lp.fun
    r = gap * gap / (g @ g)
    worst = r if worst is None else min(worst, r)
    seps.append({"z": z, "terms": terms})
print(f"float estimate of smallest dist^2: {worst:.12f}", flush=True)

out = {
    "description": f"verify_fib.py certificate for chi(R^10) <= {k}. Columns of L are the basis; "
                   "same color iff z - z' in S Z^10 (columns of S generate).",
    "k": k,
    "L": [[str(x) for x in r] for r in L],
    "S": S,
    "separations": seps,
}
Path(sys.argv[2]).write_text(json.dumps(out))
print(f"wrote {sys.argv[2]}")
