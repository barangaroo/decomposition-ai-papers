#!/usr/bin/env python3
"""Floating-point computation (not a proof) of the numbers quoted in the note's discussion:
 - the angular radius of the normal cone at a vertex of K_R (the widest normal cones), against
   arcsin(1/3), the bound below which any regular-simplex quartet illuminates (standard argument);
 - the R where the two are equal (bisection);
 - diam X for K_R / R = B[X], X = the six centres divided by R.
Standard library only."""
import math


def vertex_a(m):  # vertex (a,a,a): |(a+m, a, a)|^2 = R^2 with R = m + 1
    return (-m + math.sqrt(m * m + 6 * m + 3)) / 3


def vertex_cone_radius_deg(R):
    m = R - 1
    a = vertex_a(m)
    n = (a + m, a, a)  # one of the three outer normals at the vertex; the cone axis is (1,1,1)
    c = sum(n) / (math.sqrt(3) * math.sqrt(sum(v * v for v in n)))
    return math.degrees(math.acos(c))


def edge_cone_radius_deg(R, steps=2000):
    """Largest half-angle between the two outer normals along a vertex-free edge (sampled)."""
    m = R - 1
    a = vertex_a(m)
    best = 0.0
    for k in range(-steps, steps + 1):
        z = k / steps * a
        t = (-m + math.sqrt(m * m + 2 * (2 * m + 1 - z * z))) / 2  # edge point (t, t, z)
        n1, n2 = (t + m, t, z), (t, t + m, z)
        c = sum(p * q for p, q in zip(n1, n2)) / math.hypot(*n1) / math.hypot(*n2)
        best = max(best, math.acos(min(1.0, c)) / 2)
    return math.degrees(best)


lim = math.degrees(math.asin(1 / 3))
print(f"arcsin(1/3) = {lim:.4f} deg")
for R in (1.05, 1.5, 1.6, 2.0, 5.0, 100.0):
    print(f"R = {R:<6}  vertex normal-cone radius = {vertex_cone_radius_deg(R):.4f} deg   "
          f"edge max half-angle = {edge_cone_radius_deg(R):.4f} deg   diam X = 2(R-1)/R = {2 * (R - 1) / R:.4f}")
lo, hi = 1.0001, 3.0
for _ in range(80):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if vertex_cone_radius_deg(mid) < lim else (lo, mid)
print(f"radius = arcsin(1/3) at R = {lo:.6f}")
