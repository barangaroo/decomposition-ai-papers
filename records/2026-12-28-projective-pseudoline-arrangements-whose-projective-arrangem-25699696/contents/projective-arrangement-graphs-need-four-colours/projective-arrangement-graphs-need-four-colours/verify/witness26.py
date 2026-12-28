"""The 26-pseudoline witness (great circles with the integer plane normals of Seamons, Table 1; the coordinates
round straight-line data of Parpalak and Utkin).  Builds the projective arrangement graph in exact rational
arithmetic by two separate parametrisations, checks they agree, and checks the hypothesis of Theorem 3:
215 pairwise edge-disjoint 3-cycles, the 5 remaining edges forming a 5-cycle; then alpha <= 108 < 325/3."""
import sys, itertools
from fractions import Fraction as F
from common import graph, triangle_partition, is_single_5_cycle

NORMALS = [(460556,10000,14653),(51863,10000,7509),(37969,10000,-859),(14267,5000,415),(11104,5000,-3411),
(13917,10000,-1610),(11967,10000,-2156),(4977,5000,-584),(8776,10000,-2469),(3306,5000,-825),(707,2000,-477),
(2587,10000,-1897),(893,5000,-1306),(0,5000,-1089),(-565,2000,-543),(-1845,5000,-1123),(-2803,5000,-1555),
(-7291,10000,-2203),(-5436,5000,-1631),(-6537,5000,-1156),(-17236,10000,-3349),(-25471,10000,-1846),
(-44534,10000,-4715),(-65762,10000,821),(-1296548,10000,-76491),(0,0,1)]

def det(a, b, c):
    return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def seqs_affine(Nm):
    """Chart Z=1: circle i (b_i != 0) is the line y = s_i x + d_i; sort its crossings by x, then Z=0."""
    n = len(Nm); aff = [i for i in range(n) if Nm[i][1] != 0]
    assert aff == list(range(n - 1)) and Nm[n - 1] == (0, 0, 1)
    s = {i: F(-Nm[i][0], Nm[i][1]) for i in aff}; d = {i: F(-Nm[i][2], Nm[i][1]) for i in aff}
    seqs = {i: [j for _, j in sorted(((d[j]-d[i]) / (s[i]-s[j]), j) for j in aff if j != i)] + [n - 1] for i in aff}
    seqs[n - 1] = sorted(aff, key=lambda i: s[i])
    return seqs

def seqs_projective(Nm):
    """Each great circle parametrised by an orthogonal basis (u, v) of its plane; points p and -p identified;
    crossings sorted by the angle of (s, t) in [0, pi)."""
    n = len(Nm); out = {}
    dot = lambda x, y: sum(x[k]*y[k] for k in range(3))
    for i in range(n):
        a = Nm[i]; u = cross(a, (1, 0, 0))
        if u == (0, 0, 0): u = cross(a, (0, 1, 0))
        v = cross(a, u); pts = []
        for j in range(n):
            if j == i: continue
            p = cross(a, Nm[j]); s, t = F(dot(p, u), dot(u, u)), F(dot(p, v), dot(v, v))
            if t < 0 or (t == 0 and s < 0): s, t = -s, -t
            pts.append(((0, -s / t) if t != 0 else (1, 0), j))
        out[i] = [j for _, j in sorted(pts)]
    return out

def cyc_equal(a, b):
    k = b.index(a[0]); r = b[k:] + b[:k]
    return r == a or [r[0]] + r[1:][::-1] == a

if __name__ == "__main__":
    n = len(NORMALS)
    dets = [abs(det(NORMALS[i], NORMALS[j], NORMALS[k])) for i, j, k in itertools.combinations(range(n), 3)]
    assert min(dets) > 0, "three circles through a point"
    A, B = seqs_affine(NORMALS), seqs_projective(NORMALS)
    assert all(cyc_equal(A[l], B[l]) for l in range(n)), "the two parametrisations disagree"
    N, E = graph(A); tris, rest = triangle_partition(N, E); t = len(tris)
    assert (n, N, len(E), t) == (26, 325, 650, 215), (n, N, len(E), t)
    assert t == (n*(n-1) - 5) // 3 and is_single_5_cycle(rest)
    alpha = (t + 2) // 2
    assert 3 * alpha < N
    print("WITNESS OK: 26 great circles, %d triple determinants nonzero (min %d); both parametrisations give the same "
          "graph: %d vertices, %d edges, %d edge-disjoint 3-cycles, remaining 5 edges a 5-cycle; alpha <= %d < %d/3"
          % (len(dets), min(dets), N, len(E), t, alpha, N))
