#!/usr/bin/env python3
"""Hybrid cube-and-conquer: cubes from the exact search (mi_search_cubes), each cube refuted by
CaDiCaL 1.9.5 with a DRAT proof checked by drat-trim.

Cubes: mi_search_cubes in mode `cubes` runs the exact search (same propagation + lossless left-Aut(A)
orbit pruning as mi_search.cpp) and stops at depth d (= d B-columns placed), printing every surviving
depth-d node as a partial map {c: pi(c)}.  Exhaustiveness: for every MI bijection pi there is g in
Aut(A) such that g o pi extends one emitted cube (orbit pruning keeps one representative per orbit of the
pointwise stabiliser at every node; propagation only removes nodes with no MI extension).  Hence
"all cubes UNSAT" => no MI pi.  The symmetry argument is the only part that relies on the search code.

Per cube CNF = base CNF of sat_pair.build with sym=False (NO symmetry clauses, since the cube already
encodes a symmetry choice made with a different column order) + one unit clause x(c,p) per cube literal.
Base CNF is stored once (gzipped); each cube CNF (= base + its unit clauses, listed in cubes_d*.txt) is
written to a per-worker scratch file that the next cube overwrites; DRAT proofs are kept gzipped.
Usage: cube_search_sat.py a b depth workers
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import sys, os, time, subprocess
import multiprocessing as mp
import os
HERE = os.path.dirname(os.path.abspath(__file__))  # [package note] absolute paths of the original run replaced:
D = os.environ.get('F28_WORK', os.getcwd())         #   D = working/output dir (default: current dir)
BIN = os.environ.get('F28_BIN', os.path.join(HERE, '..', '..', 'build'))  # compiled mi_search / mi_lemma
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')
SCR = os.environ.get('F28_SCRATCH', os.path.join(D, 'scratch_cnf'))
sys.path.insert(0, HERE)
a, b, dep, W = map(int, sys.argv[1:5])
sys.argv = ['sat_pair.py', str(a), str(b)]
import sat_pair as SP
from common import read_codes, read_aut, verified_aut
from pysat.solvers import Solver

OUT = '%s/hcubes/pair_%d_%d' % (D, a, b); os.makedirs(OUT, exist_ok=True); os.makedirs(SCR, exist_ok=True)
codes = read_codes(); aut = verified_aut(codes, read_aut())
CL, nmi, nsym = SP.build(codes[a], codes[b], [tuple(range(21))], sym=False)
assert nsym == 0
NV = max(abs(l) for c in CL for l in c)
BASE = ''.join(' '.join(map(str, c)) + ' 0\n' for c in CL)
with open(OUT + '/base.cnf', 'w') as f: f.write('p cnf %d %d\n' % (NV, len(CL)) + BASE)
subprocess.run(['gzip', '-f', OUT + '/base.cnf'])
cf = OUT + '/cubes_d%d.txt' % dep
r = subprocess.run([os.path.join(BIN, 'mi_search'), 'cubes', str(a), str(b)], env=dict(os.environ, CUBEDEPTH=str(dep), CUBEFILE=cf),
                   capture_output=True, text=True).stdout
print(r.strip().replace('\n', ' | '), flush=True)
CUBES = [[tuple(map(int, t.split(':'))) for t in l.split()] for l in open(cf) if l.strip()]


def run(i):
    units = [[SP.X(c, p)] for c, p in CUBES[i]]
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=CL + units, with_proof=True) as s:
        if s.solve(): return (i, 'SAT', time.time() - t0, '')
        pr = s.get_proof()
    ts = time.time() - t0
    cnf = '%s/p%d_%d_worker%d.cnf' % (SCR, a, b, os.getpid()); prf = '%s/c%d.drat' % (OUT, i)  # per-worker scratch CNF, overwritten by next cube
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (NV, len(CL) + len(units))); f.write(BASE)
        for u in units: f.write('%d 0\n' % u[0])
    with open(prf, 'w') as f: f.write('\n'.join(pr) + '\n')
    o = subprocess.run([DRAT_TRIM, cnf, prf, '-t', '50000'], capture_output=True, text=True).stdout.replace('\r', '\n')
    v = 'VERIFIED' if '\ns VERIFIED' in '\n' + o else ('NOT_VERIFIED' if 'NOT VERIFIED' in o else 'UNKNOWN')
    subprocess.run(['gzip', '-f', prf])
    return (i, 'UNSAT', ts, v)


if __name__ == '__main__':
    t0 = time.time(); res = []
    with mp.get_context('fork').Pool(W) as P:
        for r in P.imap_unordered(run, range(len(CUBES))):
            res.append(r)
            if len(res) % 50 == 0 or r[1] != 'UNSAT' or r[3] != 'VERIFIED':
                print('progress %d/%d last=%s' % (len(res), len(CUBES), r), flush=True)
    nu = sum(r[1] == 'UNSAT' for r in res); nv = sum(r[3] == 'VERIFIED' for r in res); ns = sum(r[1] == 'SAT' for r in res)
    print('HCUBEPAIR A=%d B=%d depth=%d cubes=%d UNSAT=%d SAT=%d DRAT_VERIFIED=%d maxcube=%.1fs wall=%.0fs result=%s' % (
        a, b, dep, len(res), nu, ns, nv, max([r[2] for r in res] or [0]), time.time() - t0,
        'UNSAT_ALL_VERIFIED' if nu == len(res) == nv else ('SAT' if ns else 'INCOMPLETE')), flush=True)
