"""
Fast H_4 polytope design sweep using C99 orbit collapse: find optimal exact Z[phi] orbit
combinations maximizing eta^2 for m <= 3,500 and D <= 1,200!
"""
import time
import numpy as np
from h4_polytopes import (
    build_h4_generators_zphi, build_h4_polytope, compute_inradius_4d,
    fold_to_fundamental_chamber, zp_add, zp_to_float
)
from solve_kg4 import build_orbits_fast

roots2, gens2, rays = build_h4_generators_zphi()
w0, w1, w2, w3 = rays
rf = [np.array([zp_to_float(c) for c in r]) for r in rays]
rf_u = [r / np.linalg.norm(r) for r in rf]
Rmat = np.column_stack(rf_u)

def comb(c0, c1, c2, c3):
    out = [(0, 0)] * 4
    for c, r in zip((c0, c1, c2, c3), rays):
        if c != 0:
            for d in range(4):
                out[d] = zp_add(out[d], (c * r[d][0], c * r[d][1]))
    return tuple(out)

# Sweep 1: optimal (a*w0 + b*w3) with Base + w1 (m = 2520, D ~ 635)
print("=== SWEEP 1: w3 + w0 + w2 + w1 + (a*w0 + b*w3) [m=2520] ===")
for a, b in [(1, 1), (2, 3), (1, 2), (2, 5), (1, 3), (2, 7), (1, 4)]:
    t0 = time.time()
    poly = build_h4_polytope([w3, w0, w2, w1, comb(a, 0, 0, b)], gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    iso = build_orbits_fast(poly)
    hc = fold_to_fundamental_chamber(hole, roots2)
    bary = np.linalg.solve(Rmat, hc); bary /= np.sum(bary)
    print(f"  ({a}w0+{b}w3): m={poly['m']}, D={iso['D']}, eta={eta:.8f}, eta^2={eta2:.8f}, 1/eta^2={1/eta2:.6f}, "
          f"hole={np.round(bary, 3)}, min3={np.round(uniq_d[:3], 6)} ({time.time()-t0:.2f}s)")

# Sweep 2: without w1 (m = 1920, D ~ 383)
print("\n=== SWEEP 2: w3 + w0 + w2 + (a*w0 + b*w3) [m=1920] ===")
for a, b in [(1, 1), (2, 3), (1, 2), (2, 5), (1, 3)]:
    poly = build_h4_polytope([w3, w0, w2, comb(a, 0, 0, b)], gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    iso = build_orbits_fast(poly)
    hc = fold_to_fundamental_chamber(hole, roots2)
    bary = np.linalg.solve(Rmat, hc); bary /= np.sum(bary)
    print(f"  ({a}w0+{b}w3): m={poly['m']}, D={iso['D']}, eta={eta:.8f}, eta^2={eta2:.8f}, 1/eta^2={1/eta2:.6f}, "
          f"hole={np.round(bary, 3)}")

# Sweep 3: add one more small orbit to m=2520:
# Notice w0-w2 edge has orbit size 3600 (m+=1800), w2-w3 has orbit size 1440 (m+=720),
# w0-w1 has orbit size 2400 (m+=1200)!
# Wait: what if we use w0-w2 (m=4320)? Let's check eta^2!
print("\n=== SWEEP 3: Higher-inradius candidates (m=3240..4320) ===")
extras = [
    ("m2520(1,2) + (w2+2w3)", [w3, w0, w2, w1, comb(1, 0, 0, 2), comb(0, 0, 1, 2)]),
    ("m2520(1,2) + (w2+3w3)", [w3, w0, w2, w1, comb(1, 0, 0, 2), comb(0, 0, 1, 3)]),
    ("m2520(1,2) + (w0+w2)", [w3, w0, w2, w1, comb(1, 0, 0, 2), comb(1, 0, 1, 0)]),
    ("m2520(2,5) + (w0+w2)", [w3, w0, w2, w1, comb(2, 0, 0, 5), comb(1, 0, 1, 0)]),
    ("m2520(1,3) + (w0+w2)", [w3, w0, w2, w1, comb(1, 0, 0, 3), comb(1, 0, 1, 0)]),
    ("m2520(1,2) + (w0+w2) + (w2+3w3)", [w3, w0, w2, w1, comb(1, 0, 0, 2), comb(1, 0, 1, 0), comb(0, 0, 1, 3)]),
]
for label, seeds in extras:
    t0 = time.time()
    poly = build_h4_polytope(seeds, gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    iso = build_orbits_fast(poly)
    hc = fold_to_fundamental_chamber(hole, roots2)
    bary = np.linalg.solve(Rmat, hc); bary /= np.sum(bary)
    print(f"  [{label}]: m={poly['m']}, D={iso['D']}, nF={nF}, eta={eta:.8f}, eta^2={eta2:.8f}, 1/eta^2={1/eta2:.6f}, "
          f"hole={np.round(bary, 3)} ({time.time()-t0:.2f}s)")
