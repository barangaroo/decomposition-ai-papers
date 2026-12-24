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
LEMMA variant (cube_lemma_sat.py): same, for a 20-coordinate lemma instance file "N KA KB rows..." with cubes
from mi_lemma_cubes (left chain from the given automorphism file of A'); identical exhaustiveness argument.
Usage: cube_lemma_sat.py instance.txt autfile depth workers tag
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
INST, AUTF, dep, W, TAG = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
sys.argv = ['sat_pair.py', '0', '0']
import sat_pair as SP
from common import read_codes, read_aut, verified_aut
from pysat.solvers import Solver

OUT = '%s/hcubes/%s' % (D, TAG); os.makedirs(OUT, exist_ok=True); os.makedirs(SCR, exist_ok=True)
t = list(map(int, open(INST).read().split())); n_, ka, kb = t[:3]; Arows = t[3:3 + ka]; Brows = t[3 + ka:3 + ka + kb]
SP.N = n_; a, b = 0, 0
CL, nmi, nsym = SP.build(Arows, Brows, [tuple(range(n_))], sym=False)
assert nsym == 0
NV = max(abs(l) for c in CL for l in c)
BASE = ''.join(' '.join(map(str, c)) + ' 0\n' for c in CL)
with open(OUT + '/base.cnf', 'w') as f: f.write('p cnf %d %d\n' % (NV, len(CL)) + BASE)
subprocess.run(['gzip', '-f', OUT + '/base.cnf'])
cf = OUT + '/cubes_d%d_part%s.txt' % (dep, os.environ.get('PART', '0'))
r = subprocess.run([os.path.join(BIN, 'mi_lemma'), INST, AUTF], env=dict(os.environ, CUBEDEPTH=str(dep), CUBEFILE=cf),
                   capture_output=True, text=True).stdout
print(r.strip().replace('\n', ' | '), flush=True)
CUBES = [[tuple(map(int, t.split(':'))) for t in l.split()] for l in open(cf) if l.strip()]


def run(i):
    units = [[SP.X(c, p)] for c, p in CUBES[i]]
    t0 = time.time()
    prf0 = '%s/c%d.drat' % (OUT, i)
    if os.path.exists(prf0 + '.gz'):  # proof from an earlier (interrupted) run: re-check it, do not re-solve
        cnf = '%s/%s_worker%d.cnf' % (SCR, TAG, os.getpid()); tmp = '%s/%s_worker%d.drat' % (SCR, TAG, os.getpid())
        with open(cnf, 'w') as f:
            f.write('p cnf %d %d\n' % (NV, len(CL) + len(units))); f.write(BASE)
            for u in units: f.write('%d 0\n' % u[0])
        subprocess.run('gunzip -c %s.gz > %s' % (prf0, tmp), shell=True)
        o = subprocess.run([DRAT_TRIM, cnf, tmp, '-t', '50000'], capture_output=True, text=True).stdout.replace('\r', '\n')
        v = 'VERIFIED' if '\ns VERIFIED' in '\n' + o else ('NOT_VERIFIED' if 'NOT VERIFIED' in o else 'UNKNOWN')
        return (i, 'UNSAT', 0.0, v + '(rechecked stored proof)')
    with Solver(name='cadical195', bootstrap_with=CL + units, with_proof=True) as s:
        if s.solve(): return (i, 'SAT', time.time() - t0, '')
        pr = s.get_proof()
    ts = time.time() - t0
    cnf = '%s/%s_worker%d.cnf' % (SCR, TAG, os.getpid()); prf = '%s/c%d.drat' % (OUT, i)  # per-worker scratch CNF, overwritten by next cube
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
    order = sorted([i for i in range(len(CUBES)) if i % int(os.environ.get('PARTS', '1')) == int(os.environ.get('PART', '0'))], reverse=bool(os.environ.get('REVERSE')))
    _st = int(os.environ.get('START', '0')); order = [i for i in order if i >= _st] + [i for i in order if i < _st]
    with mp.get_context('fork').Pool(W) as P:
        for r in P.imap_unordered(run, order):
            res.append(r)
            print('CUBE %s i=%d %s %.1fs DRAT=%s' % (TAG, *r), flush=True)
    nu = sum(r[1] == 'UNSAT' for r in res); nv = sum(r[3].startswith('VERIFIED') for r in res); ns = sum(r[1] == 'SAT' for r in res)
    print('HCUBELEMMA %s depth=%d cubes=%d UNSAT=%d SAT=%d DRAT_VERIFIED=%d maxcube=%.1fs wall=%.0fs result=%s' % (
        TAG, dep, len(res), nu, ns, nv, max([r[2] for r in res] or [0]), time.time() - t0,
        'PART_ALL_VERIFIED' if nu == len(res) == nv else ('SAT' if ns else 'INCOMPLETE')), flush=True)
