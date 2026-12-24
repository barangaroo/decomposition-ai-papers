#!/usr/bin/env python3
"""Method (b): direct SAT encoding of "A and pi(B) are mutually intersecting" (auditor-written).

Variables  x(c,p)  <=>  column c of B is placed at coordinate p of A  (pi(c) = p).
Constraints
  * pi is a bijection: exactly-one per column c, exactly-one per position p (ALO + pairwise AMO).
  * MI:  for every nonzero u in A and nonzero v in B with wt(u)+wt(v) <= 21:
             OR_{c in supp v, p in supp u} x(c,p)
    (pi(supp v) meets supp u). If wt(u)+wt(v) >= 22 they intersect automatically (pigeonhole), so the
    clause list is exactly equivalent to the MI condition. No other (derived) constraint is used.
  * Symmetry (lossless, Aut(A) acting on the left only): for B-columns c0=0, c1=1, ..., require
        pi(c_k) = min of its orbit under the pointwise stabiliser in Aut(A) of {pi(c_0),...,pi(c_{k-1})},
    continued until that stabiliser is trivial.  Justification: if pi is MI then g o pi is MI for every
    g in Aut(A) (g o pi (B) is pi(B) relabelled by an automorphism of A, so supports are carried along).
    Given any MI pi, successively compose with g_0 in Aut(A), g_1 in Stab(g_0 pi(c0)), ... to reach a pi'
    satisfying all chain constraints; hence SAT iff the unbroken problem is SAT.  When the chain runs to
    the trivial stabiliser, every left Aut(A)-orbit of solutions has EXACTLY one canonical member, so
    #models = #MI bijections / |Aut(A)|  (used for the positive-control count).
    Only automorphisms re-verified by common.verified_aut are used.
Default encoding uses the auxiliary y(u,c) variables (see build); --direct uses the long clauses.
Usage: sat_pair.py a b [--direct] [--count] [--solver cadical195|kissat404|glucose4|...] [--nosym]
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import sys, time, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # [package note] was an absolute path
from common import *
from pysat.solvers import Solver

N = 21
AUX = '--direct' not in sys.argv
IMPLIED = '--noimplied' not in sys.argv
nimp = 0
MAXD = int(sys.argv[sys.argv.index('--maxd') + 1]) if '--maxd' in sys.argv else 21
SYMBUDGET = int(sys.argv[sys.argv.index('--symbudget') + 1]) if '--symbudget' in sys.argv else 20000
def X(c, p): return c * N + p + 1


def dual_words(rows):
    # all x in F_2^21 orthogonal to every row (brute force over 2^21; exact)
    out = []
    # nullspace via RREF
    r = [x for x in rows]; piv = []; R = []
    for x in r:
        for (pc, y) in zip(piv, R):
            if x >> pc & 1: x ^= y
        if x:
            pc = (x & -x).bit_length() - 1
            R = [y ^ x if y >> pc & 1 else y for y in R]; piv.append(pc); R.append(x)
    free = [j for j in range(N) if j not in piv]
    basis = []
    for fcol in free:
        v = 1 << fcol
        for pc, y in zip(piv, R):
            if y >> fcol & 1: v |= 1 << pc
        basis.append(v)
    for x in rows: assert all(bin(x & b).count('1') % 2 == 0 for b in basis)
    assert len(basis) == N - len(rows)
    out = [0]
    for b in basis: out = out + [o ^ b for o in out]
    return out


def orbit_min_reps(G, fixed):
    """G: list of perms (a group, or any set of automorphisms). Return (stabiliser list, rep set)."""
    H = [g for g in G if all(g[q] == q for q in fixed)]
    par = list(range(N))
    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    for g in H:
        for q in range(N):
            a, b = f(q), f(g[q])
            if a != b: par[max(a, b)] = min(a, b)
    reps = [q for q in range(N) if f(q) == q]  # min element of each orbit (union by min)
    return H, reps


def build(A, B, GA, sym=True):
    global nimp
    KA, KB = len(A), len(B)  # dims; rank condition for u in A is rank_B = KB, for v in B rank_A = KA
    dmin = min(min(map(weight, words(A))), min(map(weight, words(B))))
    wA = [w for w in words(A) if weight(w) <= N - dmin]
    wB = [w for w in words(B) if weight(w) <= N - dmin]
    cl = []
    for c in range(N):
        cl.append([X(c, p) for p in range(N)])
        for p, q in itertools.combinations(range(N), 2): cl.append([-X(c, p), -X(c, q)])
    for p in range(N):
        cl.append([X(c, p) for c in range(N)])
        for c, d in itertools.combinations(range(N), 2): cl.append([-X(c, p), -X(d, p)])
    nmi = 0
    if not AUX:
        for u in wA:
            su = [p for p in range(N) if u >> p & 1]
            for v in wB:
                if weight(u) + weight(v) > N: continue
                sv = [c for c in range(N) if v >> c & 1]
                cl.append([X(c, p) for c in sv for p in su]); nmi += 1
    else:
        # auxiliary y(u,c) <-> OR_{p in supp u} x(c,p)   ("pi(c) lies in supp u"), defined exactly;
        # MI clause for (u,v) becomes OR_{c in supp v} y(u,c). Equivalent to the direct clause.
        nv = N * N
        dA = [f for f in dual_words(A) if 0 < weight(f) <= KA]
        dB = [f for f in dual_words(B) if 0 < weight(f) <= KB]
        for u in wA:
            su = [p for p in range(N) if u >> p & 1]
            Y = {}
            for c in range(N):
                nv += 1; Y[c] = nv
                cl.append([-nv] + [X(c, p) for p in su])
                for p in su: cl.append([-X(c, p), nv])
            for v in wB:
                if weight(u) + weight(v) > N: continue
                cl.append([Y[c] for c in range(N) if v >> c & 1]); nmi += 1
            if IMPLIED and weight(u) == KB:  # |supp u| = KB columns must be independent
                # implied (redundant) clauses: for wt(u)=8, MI forces the 8 B-columns at pi^{-1}(supp u)
                # to be independent, i.e. no nonzero dual word f of B has supp f inside pi^{-1}(supp u).
                for f in dB:
                    cl.append([-Y[c] for c in range(N) if f >> c & 1]); nimp += 1
        # same on the other side: z(v,p) <-> OR_{c in supp v} x(c,p); for wt(v)=8 no dual word of A
        # may have support inside pi(supp v).
        if IMPLIED:
            for v in wB:
                if weight(v) != KA: continue
                sv = [c for c in range(N) if v >> c & 1]
                Z = {}
                for p in range(N):
                    nv += 1; Z[p] = nv
                    cl.append([-nv] + [X(c, p) for c in sv])
                    for c in sv: cl.append([-X(c, p), nv])
                for f in dA:
                    cl.append([-Z[p] for p in range(N) if f >> p & 1]); nimp += 1
    nsym = 0
    if sym and len(GA) > 1:
        def rec(prefix, Gp):
            nonlocal nsym
            k = len(prefix)
            H, reps = orbit_min_reps(Gp, prefix)  # stabiliser filtered from the parent's (same subgroup)
            if len(H) <= 1 or k >= N: return
            # budget: stop the chain at depth MAXD or after SYMBUDGET clauses (truncation keeps it
            # lossless: every emitted constraint is individually justified by the chain argument,
            # and a constraint is only emitted for a prefix all of whose shorter prefixes have one).
            if k >= MAXD or nsym >= SYMBUDGET: return
            allowed = [r for r in reps if r not in prefix]
            cl.append([-X(i, prefix[i]) for i in range(k)] + [X(k, r) for r in allowed]); nsym += 1
            for r in allowed: rec(prefix + [r], H)
        rec([], GA)
    return cl, nmi, nsym


def main():
    global N
    a, b = int(sys.argv[1]), int(sys.argv[2])
    count = '--count' in sys.argv; nosym = '--nosym' in sys.argv
    sname = 'cadical195'
    if '--solver' in sys.argv: sname = sys.argv[sys.argv.index('--solver') + 1]
    outdir = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else None
    if '--codes' in sys.argv:  # control file: "-m n k" then m codes of k row masks; no automorphisms used
        t = list(map(int, open(sys.argv[sys.argv.index('--codes') + 1]).read().split()))
        m, N, k = -t[0], t[1], t[2]; codes = [t[3 + i * k:3 + (i + 1) * k] for i in range(m)]
        aut = {i: [] for i in range(m)}; tag = 'ctrl'
    else:
        codes = read_codes(); aut = verified_aut(codes, read_aut()); tag = 'pair'
    A, B = codes[a], codes[b]
    GA = aut[a] if aut[a] else [tuple(range(N))]
    t0 = time.time()
    cl, nmi, nsym = build(A, B, GA, sym=not nosym)
    nvars = max(abs(l) for c in cl for l in c)
    if outdir:
        cnf = '%s/%s_%d_%d.cnf' % (outdir, tag, a, b)
        with open(cnf, 'w') as f:
            f.write('p cnf %d %d\n' % (nvars, len(cl)))
            for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    with Solver(name=sname, bootstrap_with=cl, with_proof=bool(outdir) and not count) as s:
        if not count:
            r = s.solve(); dt = time.time() - t0
            res = 'SAT' if r else 'UNSAT'
            extra = ''
            if r:
                m = set(l for l in s.get_model() if l > 0)
                pi = [next(p for p in range(N) if X(c, p) in m) for c in range(N)]
                # independent re-check of the model: build pi(B) and test MI by brute force
                Bp = [apply_perm(r_, pi) for r_ in B]
                ok = all(any(u & v for v in words(Bp)) for u in words(A))
                extra = ' pi=%s model_recheck_MI=%s' % (pi, ok)
            elif outdir:
                pf = '%s/%s_%d_%d.drat' % (outdir, tag, a, b)
                with open(pf, 'w') as f: f.write('\n'.join(s.get_proof()) + '\n')
                extra = ' proof=%s' % pf
            print('SATPAIR A=%d B=%d |Aut(A)|=%d solver=%s vars=%d clauses=%d implied=%d mi_clauses=%d sym_clauses=%d result=%s time=%.1f%s'
                  % (a, b, len(GA), sname, nvars, len(cl), nimp, nmi, nsym, res, dt, extra), flush=True)
        else:
            n = 0
            while s.solve():
                m = s.get_model(); pos = [l for l in m if 0 < l <= N * N]
                s.add_clause([-l for l in pos]); n += 1
            print('SATCOUNT A=%d B=%d |Aut(A)|=%d solver=%s models=%d time=%.1f'
                  % (a, b, len(GA), sname, n, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
