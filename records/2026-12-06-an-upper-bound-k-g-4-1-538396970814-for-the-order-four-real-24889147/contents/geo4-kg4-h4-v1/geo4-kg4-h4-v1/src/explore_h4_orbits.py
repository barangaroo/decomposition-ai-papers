"""
Explore optimal H_4-orbit polytopes in S^3 maximizing eta^2 for small m and small orbit dimension D!
"""
import time
import numpy as np
from h4_polytopes import (
    build_h4_generators_zphi, build_h4_polytope, build_h4_orbit_isometry,
    compute_inradius_4d, fold_to_fundamental_chamber, zp_add, zp_to_float
)

roots2, gens2, rays = build_h4_generators_zphi()
w0, w1, w2, w3 = rays
rf = [np.array([zp_to_float(c) for c in r]) for r in rays]
norms = [float(np.linalg.norm(r)) for r in rf]
rf_u = [r / n for r, n in zip(rf, norms)]
Rmat = np.column_stack(rf_u)

print("Ray norms:", [round(n, 6) for n in norms])
for i, name in enumerate(["w0(600)", "w1(1200)", "w2(720)", "w3(120)"]):
    print(f"  {name}: {rays[i]}, norm={norms[i]:.6f}")

def comb(c0, c1, c2, c3):
    """Exact Z[phi]^4 linear combination c0*w0 + c1*w1 + c2*w2 + c3*w3."""
    out = [(0, 0)] * 4
    for c, r in zip((c0, c1, c2, c3), rays):
        if c != 0:
            for d in range(4):
                if isinstance(c, tuple):
                    from h4_polytopes import zp_mul
                    out[d] = zp_add(out[d], zp_mul(c, r[d]))
                else:
                    out[d] = zp_add(out[d], (c * r[d][0], c * r[d][1]))
    return tuple(out)

# Note norms: ||w0|| = sqrt(8) = 2.8284, ||w1|| = sqrt(phi^2+2phi+2) = sqrt(3phi+3) ~ 2.8025,
# ||w2|| = sqrt((phi+2)^2 + 1 + (phi-1)^2) = sqrt(3phi+5+1+2-phi) = sqrt(2phi+8) ~ 3.3520, ||w3|| = 1!
# So to get ~50/50 unit blend of w0 and w3, we want w0 + 3*w3 (since ||w0|| ~ 2.8284, 3*||w3|| = 3.0)!
# Let's test exact Z[phi] seeds on edge w0-w3, edge w2-w3, edge w0-w1!

candidates = [
    ("Base: w3+w0+w2 (m=720)", [w3, w0, w2]),
    ("Base + (w0+2w3)", [w3, w0, w2, comb(1, 0, 0, 2)]),
    ("Base + (w0+3w3)", [w3, w0, w2, comb(1, 0, 0, 3)]),
    ("Base + (2w0+5w3)", [w3, w0, w2, comb(2, 0, 0, 5)]),
    ("Base + (w0+3w3) + w1", [w3, w0, w2, comb(1, 0, 0, 3), w1]),
    ("Base + (w0+3w3) + (w2+3w3)", [w3, w0, w2, comb(1, 0, 0, 3), comb(0, 0, 1, 3)]),
    ("Base + (w0+3w3) + (w2+3w3) + w1", [w3, w0, w2, comb(1, 0, 0, 3), comb(0, 0, 1, 3), w1]),
    ("Base + (w0+3w3) + (w2+4w3) + w1", [w3, w0, w2, comb(1, 0, 0, 3), comb(0, 0, 1, 4), w1]),
    ("w3+w0+w2 + (w0+3w3) + (w0+w1)", [w3, w0, w2, comb(1, 0, 0, 3), comb(1, 1, 0, 0)]),
    # Also try replacing w2 with (w2+3w3) or adding w2+w0? Wait:
    ("w3+w0 + (w0+3w3) + (w2+2w3)", [w3, w0, comb(1, 0, 0, 3), comb(0, 0, 1, 2)]),
    ("w3+w0+w2 + (w0+3w3) + (w2+3w3) + (w0+w1)", [w3, w0, w2, comb(1, 0, 0, 3), comb(0, 0, 1, 3), comb(1, 1, 0, 0)]),
]

for name, seeds in candidates:
    t0 = time.time()
    poly = build_h4_polytope(seeds, gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    hole_c = fold_to_fundamental_chamber(hole, roots2)
    bary = np.linalg.solve(Rmat, hole_c)
    bary /= np.sum(bary)
    # Only compute orbit dim D if m <= 3500 (still very fast!)
    t_orb = time.time()
    D_str = "skip"
    if poly["m"] <= 3500:
        iso = build_h4_orbit_isometry(poly)
        D_str = str(iso["D"])
    print(f"\n[{name}] ({time.time()-t0:.2f}s)")
    print(f"  m={poly['m']} pairs (2m={2*poly['m']}), D={D_str}, nF={nF}")
    print(f"  eta={eta:.10f}, eta^2={eta2:.10f}, 1/eta^2={1/eta2:.6f}")
    print(f"  hole bary (w0,w1,w2,w3): {np.round(bary, 4)}")
    print(f"  min 4 facet radii: {uniq_d[:4]}")
