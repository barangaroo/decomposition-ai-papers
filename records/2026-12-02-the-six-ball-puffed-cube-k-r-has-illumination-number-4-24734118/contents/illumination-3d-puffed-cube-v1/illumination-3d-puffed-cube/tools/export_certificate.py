#!/usr/bin/env python3
"""Write data/certificate.json: the body, the four directions (exact rationals) and the list of the
26 consistent active sets with the number of polyhedral pieces (|A|^4) that verify/verify.py shows
empty by exact Fourier-Motzkin elimination. Standard library only."""
import json, os

FACES = [(s, i) for i in range(3) for s in (1, -1)]
sets = []
for mask in range(1, 64):
    A = [FACES[j] for j in range(6) if mask >> j & 1]
    if len({i for _, i in A}) != len(A):
        continue
    sets.append({"active_set": [list(f) for f in A], "pieces": len(A) ** 4})
cert = {
    "body": "K(R,m) = intersection over s in {+1,-1}, i in {0,1,2} of the closed ball B(-s*m*e_i, R), 0 < m < R; "
            "the puffed cube K_R is m = R - 1, R > 1",
    "directions": [["-1", "0", "-1/2"], ["1", "0", "-1/2"], ["0", "-1", "1/2"], ["0", "1", "1/2"]],
    "active_set_encoding": "[s, i] means the sphere of B(-s*m*e_i, R) is active, i.e. s*x_i = max_j |x_j|",
    "claim": "for every active set A and every map k -> (s,i) in A, the system "
             "y in face F_A, mu > 0, u_k.y + mu*s*u_{k,i} >= 0 (k = 1..4) has no solution",
    "n_active_sets": len(sets),
    "n_pieces": sum(a["pieces"] for a in sets),
    "active_sets": sets,
}
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "certificate.json")
json.dump(cert, open(out, "w"), indent=1)
print("wrote data/certificate.json:", cert["n_active_sets"], "active sets,", cert["n_pieces"], "pieces")
