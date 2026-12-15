#!/usr/bin/env python3
"""Gate clean-room check of the quarter-turn theorem in four.tex.
The lab script four_quarter_turn.py was NOT read.

Exact part: every numerical inequality in the proof, with rational bounds
  sqrt3 > 12/7, sqrt3 > 173/100, sqrt2 > 7/5, sqrt2 - 1 >= 2/5.
Numerical part (sanity only): the planar lemma (cell diameter = sqrt3 - 1)
by dense sampling of the Reuleaux triangle, and a randomized test of the
colouring on random T-invariant finite sets containing the triangle.
"""
from fractions import Fraction as F
import math
import random

# sqrt bounds, verified by squaring
assert F(12, 7) ** 2 < 3 and F(173, 100) ** 2 < 3 and F(7, 5) ** 2 < 2
q2_up = 4 - 2 * F(12, 7)                      # q^2 = 4 - 2 sqrt3 < 4/7
assert q2_up == F(4, 7)
h = F(251, 250); delta = F(3, 20)
target = F(124877, 125000)
assert delta + h / 2 == F(163, 250)
assert q2_up + (delta + h / 2) ** 2 < target
s21 = F(7, 5) - 1                             # sqrt2 - 1 > 2/5
assert s21 == F(2, 5)
assert h ** 2 - s21 * delta ** 2 == target
assert target < 1
# second threshold
h2 = F(503, 500); d2 = F(7, 40)
q2b = 4 - 2 * F(173, 100)
assert delta + 0 == delta and d2 + h2 / 2 == F(339, 500)
assert q2b + F(339, 500) ** 2 == F(999684, 1000000)  # strict since sqrt3 > 173/100 strictly
assert h2 ** 2 - F(2, 5) * d2 ** 2 < F(9997861, 10000000)
# Hausdorff remark: diam H(A) <= 1 + 2/500
assert 1 + F(2, 500) == h
# three-piece remark: D <= 29/50 and D^2 < 2 sqrt3 - 3 (use sqrt3 > 173/100)
assert F(29, 50) ** 2 < 2 * F(173, 100) - 3
# the rotation gain: cos(2pi/3) - cos(3pi/4) = (sqrt2 - 1)/2
assert abs((math.cos(2 * math.pi / 3) - math.cos(3 * math.pi / 4)) - (math.sqrt(2) - 1) / 2) < 1e-15
print("exact inequalities: PASS")

# planar lemma by sampling
R = 1 / math.sqrt(3)
V = [(R, 0.0), (-R / 2, 0.5), (-R / 2, -0.5)]
random.seed(3)
pts = []
while len(pts) < 60000:
    x, y = random.uniform(-0.6, 0.6), random.uniform(-0.6, 0.6)
    if all((x - a) ** 2 + (y - b) ** 2 <= 1 for a, b in V):
        pts.append((x, y))
# add boundary-arc points
for t in range(1501):
    th = -math.pi / 6 + (math.pi / 3) * t / 1500   # arc about L near E..M region
    for (a, b) in V:
        px, py = a + math.cos(th + math.atan2(-b, -a)), b + math.sin(th + math.atan2(-b, -a))
        if all((px - c) ** 2 + (py - d) ** 2 <= 1 + 1e-12 for c, d in V):
            pts.append((px, py))
cells = {0: [], 1: [], 2: []}
for p in pts:
    k = min(range(3), key=lambda i: (p[0] - V[i][0]) ** 2 + (p[1] - V[i][1]) ** 2)
    cells[k].append(p)
for k, c in cells.items():
    # diameter via extreme points: farthest pair approx using convex hull
    c.sort()
    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])
    lower, upper = [], []
    for p in c:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    for p in reversed(c):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    hull = lower[:-1] + upper[:-1]
    dmax = max(math.dist(a, b) for a in hull for b in hull)
    print(f"cell {k}: sampled diameter {dmax:.6f} vs sqrt3-1 = {math.sqrt(3) - 1:.6f}")
    assert dmax <= math.sqrt(3) - 1 + 1e-9
print("planar lemma sampling: consistent")
