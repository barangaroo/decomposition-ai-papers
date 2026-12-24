#!/usr/bin/env python3
"""Branching on the image of a distinguished B-column s (B's special coordinate for odd codes), with
two-sided lossless symmetry breaking; each branch is a separate CNF with its own DRAT certificate.

Notation: pi : cols(B) -> positions(A), MI pairs (A, pi(B)).  Solutions are closed under
pi -> g o pi o h  (g in Aut(A) on positions, h in Aut(B) on columns), because relabelling A by an
automorphism of A, or B by an automorphism of B, preserves both codes.

Branching scheme (input: column s of B; G_A = Aut(A); H_B = Stab_{Aut(B)}(s), which is all of Aut(B) when s
is B's unique special coordinate since automorphisms preserve the set of coordinates lying in no
weight-8 word):
 (1) p := pi(s).  Replacing pi by g o pi (g in G_A) replaces p by g(p), so p may be taken to be the minimum
     of its G_A-orbit: one branch per G_A-orbit representative p.
 (2) In branch p fix q0 := least position != p.  Replacing pi by pi o h with h in H_B keeps pi(s)=p
     (h fixes s) and replaces pi^{-1}(q0) by h^{-1}(pi^{-1}(q0)); hence pi^{-1}(q0) may be taken to be the
     minimum of its H_B-orbit on columns:  clause  OR_{r in reps(H_B)} x(r, q0).
 (3) Then a left chain with K = pointwise stabiliser of {p, q0} in G_A: for the columns c_0 < c_1 < ... (all
     columns except s), pi(c_k) = min of its orbit under the pointwise stabiliser in K of
     {pi(c_0),...,pi(c_{k-1})}.  Every g used fixes p and q0 and the earlier images pointwise, so
     pi(s)=p, pi^{-1}(q0) and the earlier chain constraints are all preserved.  (q0 stays an allowed
     image: it is a fixed point, hence its own orbit minimum.)
 Applying (1), (2), (3) in order to any MI pi yields an MI pi' satisfying all clauses of one branch, so
 "all branches UNSAT" => no MI pi.  The order matters: the right action (2) is applied before the left
 chain (3) and the left chain never moves p or q0, so the two actions do not interfere.
Note: the reduction below is valid for ANY branch p = pi(s) (not only p = s_A): v in B_even vanishes at s,
so pi(v) vanishes at p.  `lemma a b p s` refutes branch p on 20 coordinates.
Special branch (odd A, odd B, s = s_B special, p = s_A special): instead of the 21-coordinate CNF we can
 prove the C20/codim-1 statement for THIS pair: if pi(s_B)=s_A, every v in B_even = {v in B: v(s_B)=0}
 has pi(v) zero at s_A, so u in A and pi(v) meet inside the other 20 coordinates.  Hence MI(A,pi(B))
 implies MI(A', pi'(E)) with A' = A punctured at s_A ([20,8]) and E = B_even punctured at s_B ([20,7]).
 `lemma` mode refutes the latter directly (symmetry: left chain with Aut(A) restricted to the 20
 coordinates; every g in Aut(A) fixes s_A, restrictions are re-verified as automorphisms of A').
 Either way the branch p = s_A is also run as an ordinary 21-coordinate branch when `--direct-sp` is given.
Usage:
  branch_pair.py branches a b s workers [--count]   (s = column of B; branches run in parallel)
  branch_pair.py lemma a b sA sB
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import sys, os, time, subprocess, itertools
import multiprocessing as mp
import os
HERE = os.path.dirname(os.path.abspath(__file__))  # [package note] absolute paths of the original run replaced:
D = os.environ.get('F28_WORK', os.getcwd())         #   D = working/output dir (default: current dir)
BIN = os.environ.get('F28_BIN', os.path.join(HERE, '..', '..', 'build'))  # compiled mi_search / mi_lemma
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')
SCR = os.environ.get('F28_SCRATCH', os.path.join(D, 'scratch_cnf'))
sys.path.insert(0, HERE)
mode = sys.argv[1]
ARGS = sys.argv[2:]
sys.argv = ['sat_pair.py', '0', '0']
import sat_pair as SP
from common import read_codes, read_aut, verified_aut, words, weight, apply_perm, is_aut, rank
from pysat.solvers import Solver

OUTD = D + '/branches'; os.makedirs(OUTD, exist_ok=True)
codes = read_codes(); aut = verified_aut(codes, read_aut())


def reps_of(G, fixed, n):
    H = [g for g in G if all(g[q] == q for q in fixed)]
    par = list(range(n))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for g in H:
        for q in range(n):
            u, v = f(q), f(g[q])
            if u != v: par[max(u, v)] = min(u, v)
    return H, [q for q in range(n) if f(q) == q]


def solve_write(tag, CL, count=False, A=None, B=None):
    NV = max(abs(l) for c in CL for l in c)
    cnf = '%s/%s.cnf' % (OUTD, tag)
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (NV, len(CL)))
        for c in CL: f.write(' '.join(map(str, c)) + ' 0\n')
    t0 = time.time()
    if count:
        models = []
        with Solver(name='cadical195', bootstrap_with=CL) as s:
            while s.solve():
                m = set(l for l in s.get_model() if 0 < l <= SP.N * SP.N)
                pi = [next(p for p in range(SP.N) if SP.X(c, p) in m) for c in range(SP.N)]
                models.append(pi); s.add_clause([-SP.X(c, pi[c]) for c in range(SP.N)])
        subprocess.run(['gzip', '-f', cnf])
        return (tag, 'MODELS', len(models), time.time() - t0, models)
    with Solver(name=os.environ.get('SOLVER', 'cadical195'), bootstrap_with=CL, with_proof=True) as s:
        r = s.solve(); ts = time.time() - t0
        if r:
            m = set(l for l in s.get_model() if l > 0)
            pi = [next(p for p in range(SP.N) if SP.X(c, p) in m) for c in range(SP.N)]
            subprocess.run(['gzip', '-f', cnf])
            return (tag, 'SAT', ts, 'pi=%s' % pi)
        prf = '%s/%s.drat' % (OUTD, tag)
        with open(prf, 'w') as f: f.write('\n'.join(s.get_proof()) + '\n')
    try:
        o = subprocess.run([DRAT_TRIM, cnf, prf, '-t', '50000'], capture_output=True, text=True).stdout.replace('\r', '\n')
    except FileNotFoundError:  # [package note] drat-trim not installed: proof is still written, verdict NOT_CHECKED
        o = 'NOT_CHECKED'
    v = 'VERIFIED' if '\ns VERIFIED' in '\n' + o else ('NOT_VERIFIED' if 'NOT VERIFIED' in o else ('NOT_CHECKED' if o == 'NOT_CHECKED' else 'UNKNOWN'))
    subprocess.run(['gzip', '-f', cnf, prf])
    return (tag, 'UNSAT', ts, 'DRAT=' + v)


def branch_cnf(a, b, s, p):
    n = SP.N; A, B = codes[a], codes[b]
    GA = aut[a] or [tuple(range(n))]; GB = aut[b] or [tuple(range(n))]
    CL, _, _ = SP.build(A, B, [tuple(range(n))], sym=False)
    CL = [list(c) for c in CL]
    CL.append([SP.X(s, p)])                                   # (1) pi(s) = p
    q0 = min(q for q in range(n) if q != p)
    HB, repsB = reps_of(GB, [s], n)                            # H_B = Stab_{Aut(B)}(s)
    CL.append([SP.X(r, q0) for r in repsB if r != s])          # (2) pi^{-1}(q0) in reps(H_B)
    chain_cols = [c for c in range(n) if c != s]
    cnt = [0]
    def rec(prefix):                                           # (3) left chain with Stab_A(p,q0)
        k = len(prefix)
        if k >= len(chain_cols) or cnt[0] >= 20000: return
        H, reps = reps_of(GA, [p, q0] + prefix, n)
        if len(H) <= 1: return
        allowed = [r for r in reps if r != p and r not in prefix]
        CL.append([-SP.X(chain_cols[i], prefix[i]) for i in range(k)] + [SP.X(chain_cols[k], r) for r in allowed]); cnt[0] += 1
        for r in allowed: rec(prefix + [r])
    rec([])
    return CL, q0, len(repsB), cnt[0]


def run_branch(args):
    a, b, s, p, count = args
    CL, q0, nrb, nch = branch_cnf(a, b, s, p)
    r = solve_write('pair_%d_%d_s%d_p%d' % (a, b, s, p), CL, count=count)
    return (p, q0, nrb, nch) + r[1:]


if __name__ == '__main__':
    if mode == 'branches':
        a, b, s, W = map(int, ARGS[:4]); count = '--count' in ARGS
        GA = aut[a] or [tuple(range(21))]
        _, repsA = reps_of(GA, [], 21)
        skip = [int(x) for x in ARGS[ARGS.index('--skip') + 1].split(',')] if '--skip' in ARGS else []
        todo = [p for p in repsA if p not in skip]
        print('BRANCHES pair A=%d B=%d s=%d Aut(A)-orbit reps=%s skipped(lemma)=%s' % (a, b, s, repsA, skip), flush=True)
        t0 = time.time(); allm = []
        with mp.get_context('fork').Pool(min(W, len(todo))) as P:
            for r in P.imap_unordered(run_branch, [(a, b, s, p, count) for p in todo]):
                if count:
                    allm += r[-1]; print('BRANCH p=%d q0=%d |repsB|=%d chain=%d MODELS=%d time=%.1f' % (r[0], r[1], r[2], r[3], r[5], r[6]), flush=True)
                else:
                    print('BRANCH A=%d B=%d p=%d q0=%d |repsB|=%d chain=%d %s time=%.1f %s' % (a, b, *r), flush=True)
        if count:  # expand: copies g(pi(B)) for g in Aut(A), deduplicated by RREF
            B = codes[b]; S = set()
            def rref(rows):
                r = list(rows); out = []
                for c in range(21):
                    piv = next((i for i in range(len(r)) if r[i] >> c & 1), None)
                    if piv is None: continue
                    x = r.pop(piv); r = [y ^ x if y >> c & 1 else y for y in r]
                    out = [y ^ x if y >> c & 1 else y for y in out] + [x]
                return tuple(sorted(out))
            for pi in allm:
                Bp = [apply_perm(r_, pi) for r_ in B]
                for g in GA: S.add(rref([apply_perm(r_, g) for r_ in Bp]))
            print('COUNT total models=%d distinct MI copies after Aut(A)-expansion=%d' % (len(allm), len(S)), flush=True)
        print('done wall=%.0fs' % (time.time() - t0), flush=True)
    elif mode == 'lemma':
        a, b, sA, sB = map(int, ARGS[:4])
        A, B = codes[a], codes[b]
        def punct(x, j): return (x & ((1 << j) - 1)) | ((x >> (j + 1)) << j)
        # B_even = {v in B : v(sB)=0}: basis by eliminating bit sB
        rows = list(B); piv = next(i for i in range(8) if rows[i] >> sB & 1)
        Ev = [rows[i] ^ rows[piv] if rows[i] >> sB & 1 else rows[i] for i in range(8) if i != piv]
        A20 = [punct(x, sA) for x in A]; E20 = [punct(x, sB) for x in Ev]
        assert rank(A20) == 8 and rank(E20) == 7 and all(not (v >> sB & 1) for v in Ev)
        perm20 = []
        for g in aut[a]:
            if g[sA] != sA: continue   # only Stab_Aut(A)(sA) restricts to automorphisms of A punctured at sA
            h = [punct(1 << g[j], sA).bit_length() - 1 for j in range(21) if j != sA]
            assert is_aut(A20, h); perm20.append(tuple(h))
        if '--autfile' in ARGS:  # extra automorphisms of A' (e.g. all of Aut(C20)); each one re-verified
            for l in open(ARGS[ARGS.index('--autfile') + 1]):
                h = tuple(map(int, l.split()))
                if len(h) == 20:
                    assert is_aut(A20, h); perm20.append(h)
        tagx = ''
        if '--swap' in ARGS:  # MI is symmetric: solve MI(E, pi(A')) with the left chain from Aut(B) restricted
            permE = []
            for g in aut[b]:
                if g[sB] != sB: continue
                h = tuple(punct(1 << g[j], sB).bit_length() - 1 for j in range(21) if j != sB)
                assert is_aut(E20, h); permE.append(h)
            A20, E20, perm20 = E20, A20, permE; tagx = '_swap'
        SP.N = 20
        print('LEMMA pair A=%d B=%d: A punctured at %d = [20,%d,%d], E = B_even punctured at %d = [20,%d,%d], |Aut used|=%d' % (
            a, b, sA, rank(A20), min(map(weight, words(A20))), sB, rank(E20), min(map(weight, words(E20))), len(perm20)), flush=True)
        CL, nmi, nsym = SP.build(A20, E20, perm20, sym=True)
        tagx += os.environ.get('TAGX', ''); r = solve_write('lemma_%d_%d_p%d_s%d%s' % (a, b, sA, sB, tagx), CL)
        print('LEMMA%s A=%d B=%d p=%d s=%d result=%s time=%.1f %s mi=%d sym=%d' % (tagx, a, b, sA, sB, r[1], r[2], r[3], nmi, nsym), flush=True)
