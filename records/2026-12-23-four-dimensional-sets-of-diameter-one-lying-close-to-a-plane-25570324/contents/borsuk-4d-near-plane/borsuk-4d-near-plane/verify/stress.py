"""Stress tests for every computational statement of the paper.

1. Independent recomputation: the two triangle checkers and the integer replay agree on the
   certificate; the clipping check and the area check of the hexagon split give the same
   maximum; the twelve-point obstruction is recomputed from coordinates; the two planar
   programs both stay below 5953/10000.
2. Boundary cases: thickness 391/1000 passes and 392/1000 fails for the hexagon split;
   1607/4000 passes and 402/1000 fails for the planar bound; the three-piece planar base case;
   the identity behind the limit (1+sqrt5)/8 of the lifting estimate.
3. Mutations: corrupted certificates, moved walls, dropped cases and thicker bodies must be
   rejected. Every mutation is run in a subprocess and must exit with an error.
4. Every verifier refuses to run under python -O.
"""
import json
import os
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable
SCRIPTS = ['triangle_check.py', 'triangle_check2.py', 'triangle_replay.py', 'hexagon_split.py',
           'hexagon_replay.py', 'product_obstruction.py', 'planar_fans.py', 'planar_outer.py']


def run(args, optimize=False):
    cmd = [PY] + (['-O'] if optimize else []) + ['-B'] + args
    return subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, timeout=900)


def accepts(args):
    r = run(args)
    assert r.returncode == 0, (args, r.stdout[-400:], r.stderr[-400:])
    return r.stdout


def rejects(args):
    r = run(args)
    assert r.returncode != 0, ('mutation accepted', args, r.stdout[-400:])
    return r.stderr


rejected = 0
CERT = os.path.join('data', 'triangle_cert.json')

# ---- Theorem 2: the triangle certificate ------------------------------------------------------
out1 = accepts(['triangle_check.py', CERT])
out2 = accepts(['triangle_check2.py', CERT])
out3 = accepts(['triangle_replay.py'])
assert 'boxes 1817' in out1 and 'boxes 1817' in out2
# the replay prints the exact maximal squared ratio; it must lie below the bound printed by check.py
line = [l for l in out3.splitlines() if l.startswith('Maximum ratio:')][0]
num, den = line.split()[2].split('/')
exact = F(int(num), int(den))
assert exact < F(999996, 10**6) and exact > F(999995, 10**6)
assert '<= 0.999996' in out1
print('triangle certificate: three programs accept 1817 boxes; exact maximum', float(exact))

for flag in ('--thick', '--drop', '--wall', '--neg-face'):
    rejects(['triangle_check.py', CERT, flag]); rejected += 1

base = json.load(open(os.path.join(HERE, CERT)))


def mutated(edit):
    c = json.loads(json.dumps(base))
    edit(c)
    fd, path = tempfile.mkstemp(suffix='.json')
    with os.fdopen(fd, 'w') as f:
        json.dump(c, f)
    return path


def m_thick(c): c['zeta'] = [54, 100]
def m_thin_margin(c): c['zeta'] = [441, 1000]   # the certificate is tight: 0.441 must already fail
def m_drop(c): c['boxes'].pop()
def m_wall(c): c['walls'][0][3] += 150
def m_neg_mult(c): c['boxes'][0][5][0][0][1] = -1
def m_face4(c): c['boxes'][0][0] = 4
def m_float_face(c): c['boxes'][0][0] = float(c['boxes'][0][0])
def m_face_label(c):  # face 3 omitted, face 2 duplicated under label -1
    c['boxes'] = [b for b in c['boxes'] if b[0] != 3] + [[-1] + b[1:] for b in c['boxes'] if b[0] == 2]
def m_short_wall(c): c['walls'][2] = c['walls'][2][:4]


for edit in (m_thick, m_thin_margin, m_drop, m_wall, m_neg_mult, m_face4, m_float_face, m_face_label, m_short_wall):
    p = mutated(edit)
    try:
        for prog in ('triangle_check.py', 'triangle_check2.py'):
            rejects([prog, p]); rejected += 1
    finally:
        os.remove(p)
# the replay pins the certificate digest: a changed file must be refused
p = mutated(m_wall)
try:
    raw = open(p, 'rb').read()
    tmpdir = tempfile.mkdtemp()
    os.makedirs(os.path.join(tmpdir, 'data'))
    open(os.path.join(tmpdir, 'data', 'triangle_cert.json'), 'wb').write(raw)
    src = open(os.path.join(HERE, 'triangle_replay.py')).read()
    open(os.path.join(tmpdir, 'triangle_replay.py'), 'w').write(src)
    r = subprocess.run([PY, '-B', 'triangle_replay.py'], cwd=tmpdir, capture_output=True, text=True)
    assert r.returncode != 0; rejected += 1
finally:
    os.remove(p)
print('triangle certificate: all mutations rejected')

# ---- Proposition 3: the hexagon split -------------------------------------------------------
D = F(225523632237427, 582116479702572)
outA = accepts(['hexagon_split.py'])
outB = accepts(['hexagon_replay.py'])
assert 'planar maximum %s' % D in outA and ('d^2 = %s' % D) in outB
assert D + 4 * F(391, 1000) ** 2 < 1 < D + 4 * F(392, 1000) ** 2
outbase = accepts(['hexagon_split.py', '--base'])
assert 'planar maximum 3/4' in outbase      # the classical three-piece split of the hexagon
for flag in ('--thick', '--wall'):
    rejects(['hexagon_split.py', flag]); rejected += 1
print('hexagon split: both programs give the maximum', D)

# ---- Proposition 4: twelve points, recomputed from coordinates -------------------------------
# Vertices of the regular hexagon of width 1 have squared norm 1/3; cos of multiples of 60 degrees.
COS = [F(1), F(1, 2), F(-1, 2), F(-1), F(-1, 2), F(1, 2)]
def plan2(i, j): return F(2, 3) * (1 - COS[(i - j) % 6])
assert [plan2(0, k) for k in range(4)] == [0, F(1, 3), 1, F(4, 3)]
pts = [(i, s) for i in range(6) for s in (1, -1)]
def sq(p, q, h2): return plan2(p[0], q[0]) + (4 * h2 if p[1] != q[1] else 0)
assert all(any(sq(p, q, F(1, 6)) >= 1 for p, q in combinations(T, 2)) for T in combinations(pts, 3))
# at height 39/100 three triples fit, so the bound 1/sqrt6 is where this argument starts
assert any(all(sq(p, q, F(39, 100) ** 2) < 1 for p, q in combinations(T, 2)) for T in combinations(pts, 3))
accepts(['product_obstruction.py'])
rejects(['product_obstruction.py', '--mutate']); rejected += 1
print('twelve-point obstruction: recomputed, every triple has a pair at squared distance >= 1')

# ---- Lemma 6 and Theorem 1: the planar five-part bound ---------------------------------------
outF = accepts(['planar_fans.py'])
outO = accepts(['planar_outer.py'])
assert 'Largest upper bound in millionths 595215' in outF
assert 'All five outer polygons pass at 1607/4000.' in outO
vals = [int(l.split()[-2]) for l in outO.splitlines() if l.endswith('billionths')]
assert len(vals) == 5 and max(vals) <= 5953 ** 2 * 10   # upper bounds in billionths on squared diameters, at most 0.5953^2
assert F(5953, 10000) ** 2 + 4 * F(1607, 4000) ** 2 == F(49999717, 50000000)
assert F(5953, 10000) ** 2 + 4 * F(402, 1000) ** 2 > 1
assert 'squared diameter 4/3' in accepts(['planar_fans.py', '--base'])
accepts(['planar_outer.py', '--base'])
for args in (['planar_fans.py', '--mutate'], ['planar_fans.py', '--thick'],
             ['planar_outer.py', '--drop'], ['planar_outer.py', '--mutate']):
    rejects(args); rejected += 1
print('planar bound: both programs below 5953/10000, controls rejected')

# ---- Remark 1: limit of the lifting estimate. sin^2(pi/5) = (5-sqrt5)/8 and 4((1+sqrt5)/8)^2 = (3+sqrt5)/8.
# Elements a+b*sqrt5 as pairs (a,b).
sin2 = (F(5, 8), F(-1, 8)); t2x4 = (F(3, 8), F(1, 8))
assert (sin2[0] + t2x4[0], sin2[1] + t2x4[1]) == (1, 0)

# ---- python -O refusal --------------------------------------------------------------------
for s in SCRIPTS + ['stress.py']:
    args = [s, CERT] if s.startswith('triangle_check') else [s]
    r = run(args, optimize=True)
    assert r.returncode != 0 and 'Verification requires assertions' in r.stderr, s
print('optimized execution refused by all %d programs' % (len(SCRIPTS) + 1))
print('Stress tests passed: %d mutations rejected.' % rejected)
