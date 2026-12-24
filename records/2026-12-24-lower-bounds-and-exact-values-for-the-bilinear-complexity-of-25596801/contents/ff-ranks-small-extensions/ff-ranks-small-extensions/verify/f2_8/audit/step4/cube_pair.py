#!/usr/bin/env python3
"""Cube-and-conquer for hard pairs, each cube DRAT-checked.

Base CNF F = exactly the CNF of sat_pair.build (same encoding, same symmetry clauses).
Cubes: for every ordered pair (p0, p1) of distinct positions, cube = F + units x(0,p0), x(1,p1)
(B-column 0 placed at p0, B-column 1 placed at p1).
Exhaustiveness: in every model of F, pi is a bijection (exactly-one constraints), so pi(0)=p0 and pi(1)=p1
for exactly one ordered pair p0 != p1 -- the 420 cubes cover every assignment, independent of the
symmetry clauses.  Cubes that contradict the symmetry clauses of F are refuted by unit propagation and
get (tiny) DRAT proofs as well; nothing is skipped.  F is UNSAT iff every cube is UNSAT.
Each cube CNF is written to disk, solved with CaDiCaL 1.9.5 (PySAT) with proof logging, and checked
with drat-trim; artefacts are gzipped.
Usage: cube_pair.py a b workers
"""
import sys, os, time, subprocess, gzip
import multiprocessing as mp
sys.argv_saved = list(sys.argv)
import os
HERE = os.path.dirname(os.path.abspath(__file__))  # [package note] absolute paths of the original run replaced:
D = os.environ.get('F28_WORK', os.getcwd())         #   D = working/output dir (default: current dir)
BIN = os.environ.get('F28_BIN', os.path.join(HERE, '..', '..', 'build'))  # compiled mi_search / mi_lemma
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')
SCR = os.environ.get('F28_SCRATCH', os.path.join(D, 'scratch_cnf'))
sys.path.insert(0, HERE)
a, b, W = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
sys.argv = ['sat_pair.py', str(a), str(b)]  # default options of sat_pair (aux + implied + sym budget)
import sat_pair as SP
from common import read_codes, read_aut, verified_aut
from pysat.solvers import Solver

codes = read_codes(); aut = verified_aut(codes, read_aut())
GA = aut[a] if aut[a] else [tuple(range(21))]
CL, nmi, nsym = SP.build(codes[a], codes[b], GA, sym=True)
NV = max(abs(l) for c in CL for l in c)
OUT = '%s/cubes/pair_%d_%d' % (D, a, b); os.makedirs(OUT, exist_ok=True)
BASE = ''.join(' '.join(map(str, c)) + ' 0\n' for c in CL)


def run(cube):
    p0, p1 = cube
    units = [[SP.X(0, p0)], [SP.X(1, p1)]]
    name = '%s/c_%d_%d' % (OUT, p0, p1)
    with open(name + '.cnf', 'w') as f:
        f.write('p cnf %d %d\n' % (NV, len(CL) + 2)); f.write(BASE)
        for u in units: f.write('%d 0\n' % u[0])
    t0 = time.time()
    with Solver(name='cadical195', bootstrap_with=CL + units, with_proof=True) as s:
        r = s.solve()
        if r:
            return (p0, p1, 'SAT', time.time() - t0, '')
        with open(name + '.drat', 'w') as f: f.write('\n'.join(s.get_proof()) + '\n')
    ts = time.time() - t0
    o = subprocess.run([DRAT_TRIM, name + '.cnf', name + '.drat', '-t', '50000'],
                       capture_output=True, text=True).stdout.replace('\r', '\n')
    v = 'VERIFIED' if '\ns VERIFIED' in '\n' + o else ('NOT_VERIFIED' if 'NOT VERIFIED' in o else 'UNKNOWN')
    subprocess.run(['gzip', '-f', name + '.cnf', name + '.drat'])
    return (p0, p1, 'UNSAT', ts, v)


if __name__ == '__main__':
    cubes = [(p0, p1) for p0 in range(21) for p1 in range(21) if p0 != p1]
    t0 = time.time(); res = []
    with mp.get_context("fork").Pool(W) as P:
        for r in P.imap_unordered(run, cubes):
            res.append(r); print('CUBE %d %d p0=%d p1=%d %s %.1fs DRAT=%s' % (a, b, *r), flush=True)
    nu = sum(1 for r in res if r[2] == 'UNSAT'); nv = sum(1 for r in res if r[4] == 'VERIFIED')
    ns = sum(1 for r in res if r[2] == 'SAT')
    print('CUBEPAIR A=%d B=%d cubes=%d UNSAT=%d SAT=%d DRAT_VERIFIED=%d wall=%.0fs result=%s' % (
        a, b, len(res), nu, ns, nv, time.time() - t0,
        'UNSAT_ALL_VERIFIED' if nu == len(res) == nv else ('SAT' if ns else 'INCOMPLETE')), flush=True)
