#!/usr/bin/env python3
"""Float sanity cross-check (NOT a proof) of the exact clean-room result: sample boundary points of
K_R = intersection of B(-s(R-1)e_i, R), compute the true active set from the geometry (tolerance), and
the best illumination margin  max_k min_{active j} -<u_k, n_j>/(|u_k||n_j|).  Also tests the active-set
characterisation A(x) = {(s,i): s x_i = ||x||_inf} used in the exact proof, and compares the campaign's
stated margin a_R/(sqrt5 R)."""
import math, random

U = [(-1, 0, -0.5), (1, 0, -0.5), (0, -1, 0.5), (0, 1, 0.5)]
FACES = [(s, i) for i in range(3) for s in (1, -1)]


def boundary_point(d, R, m):
    # ray r*d from origin: exits ball centre c=-s m e_i at r solving |r d - c|^2 = R^2
    best = None
    for s, i in FACES:
        c = [0.0, 0.0, 0.0]; c[i] = -s * m
        b = -2 * sum(d[j] * c[j] for j in range(3)); cc = sum(v * v for v in c) - R * R
        r = (-b + math.sqrt(b * b - 4 * cc)) / 2
        best = r if best is None else min(best, r)
    return [best * v for v in d]


def margin_at(x, R, m, tol):
    act = []
    for s, i in FACES:
        c = [0.0, 0.0, 0.0]; c[i] = -s * m
        if abs(math.dist(x, c) - R) < tol:
            act.append((s, i))
    M = max(abs(v) for v in x)
    pred = [(s, i) for s, i in FACES if abs(s * x[i] - M) < tol * 10]
    normals = []
    for s, i in act:
        n = list(x); n[i] += s * m
        L = math.sqrt(sum(v * v for v in n)); normals.append([v / L for v in n])
    best = -9
    for u in U:
        Lu = math.sqrt(sum(v * v for v in u))
        best = max(best, min(-sum(u[j] * n[j] for j in range(3)) / Lu for n in normals))
    return best, set(act) == set(pred), len(act)


def corner_a(m):
    return (-m + math.sqrt(m * m + 6 * m + 3)) / 3


random.seed(1)
for R in [1.05, 1.2, 1.5, 1.6, 2.0, 5.0, 20.0, 100.0, 1000.0]:
    m = R - 1
    worst = 9; mism = 0; n = 0
    pts = []
    for _ in range(40000):
        d = [random.gauss(0, 1) for _ in range(3)]; L = math.sqrt(sum(v * v for v in d)); d = [v / L for v in d]
        pts.append(boundary_point(d, R, m))
    a = corner_a(m)
    for sx in (1, -1):  # corners and dense edge samples, explicitly
        for sy in (1, -1):
            for sz in (1, -1):
                pts.append([sx * a, sy * a, sz * a])
    for t in [k / 2000 for k in range(-2000, 2001)]:
        # vertical edge x=y=s(t), z = t*a  (s from 2s^2+2ms+z^2-(2m+1)=0)
        z = t * a; s = (-m + math.sqrt(m * m + 2 * (2 * m + 1 - z * z))) / 2
        for sx in (1, -1):
            for sy in (1, -1):
                for perm in [(0, 1, 2), (0, 2, 1), (2, 1, 0)]:
                    v = [0, 0, 0]; v[perm[0]] = sx * s; v[perm[1]] = sy * s; v[perm[2]] = z
                    pts.append(v)
    for x in pts:
        mg, okpred, k = margin_at(x, R, m, 1e-9 * max(1, R))
        worst = min(worst, mg); mism += (not okpred); n += 1
    print(f"R={R:<8} points={n} worst best-margin={worst:.6g}  active-set-characterisation mismatches={mism}"
          f"  campaign a_R/(sqrt5 R)={corner_a(m)/(math.sqrt(5)*R):.6g}")
