#!/usr/bin/env python3
"""Refute ONE degree pair (R,C) with the root-column split of ../g8-m26-29 (Lemmas 1-5 there), with cake_lpr.
Usage: rootpair.py m n e LINE [--jobs 4] [--timeout 1800]      LINE = 0-based line of pairs_m_n_e.txt
       rootpair.py m n e LINE --audit                          recompute the case list and all CNF hashes

Needs R and C with minimum degree 3.  Then Lemmas 1-5 apply with r2 = c2 = 0 to every graph with this pair, whatever is known about smaller cells: NO input bound is used.
The case list is shapes.cases(m,n,e) restricted to cases that agree with the pair:
  - the column sizes in the case (root, children, free columns: all n columns) are exactly C;
  - for each t, at most as many root rows have degree >= t as R has entries >= t.
Both hold for the case of any graph with degrees (R,C), so its case is in the restricted list.
The CNF is encode_root.build plus, for each t = 4..max(R)+1: at most #{entries of R >= t} rows have degree >= t (counters implied in one direction only, so no graph is lost).
Splitting.  A case that does not finish is split on the free part of the leaves of the first child column, one leaf row after the other ('split' = counts of these rows,
e.g. 1.1/2.0).  Proof that the parts cover the case, in the labelling of Lemma 5: let y_1,y_2,.. be those leaf rows.  They share the first child column, so no free column contains two of
them.  Take a class of free columns of equal size, ordered lex non-increasing, and suppose y_1..y_(r-1) have ones exactly in its first p columns.  The other columns of the class are 0 in all rows before y_r
(root rows meet no free column), so y_r decides their order: its ones come first among them, and it is 0 on the first p columns.  So y_r is given by its number of ones per class, at most
the columns left in the class, with sum d-1 where 3 <= d = deg(y_r) <= max(R).  children() lists all these vectors.
Ledger rootpair_m_n_e.csv: pair,shape,sizes,split,cnf_sha,proof_sha,proof_bytes,verdict,seconds.  A node is covered if it is verified, or if it has children and all are covered."""
import argparse, csv, hashlib, itertools, os, subprocess, sys, tempfile, time
from collections import Counter
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(1, HERE + '/../g8-m26-29')
import encode_root as er, shapes as sh
from run_rooted import pairs
BIN = HERE + '/../../f42-work/bin'; OK = 's VERIFIED UNSAT'
def name(c): return er.show(c[0]), ''.join(map(str, c[1])) or '-'
def case_list(m, n, e, R, C):
    assert len(R) == m and len(C) == n and sum(R) == sum(C) == e and min(R) >= 3 and min(C) >= 3 and max(C) <= 9
    C = Counter(C); out = []
    for s, q in sh.cases(m, n, e):
        if Counter([len(s)] + [k for t in s for k in t] + list(q)) == C and \
           all(sum(len(t) + 1 >= d for t in s) <= sum(r >= d for r in R) for d in range(4, n + 1)): out.append((s, q))
    return out
def classes(q): return [(k, q.count(k)) for k in sorted(set(q), reverse=True)]
def children(R, c, split):
    """count vectors of the next leaf row; None if the first child column has no further leaf"""
    s, q = c
    if len(split) >= s[0][0] - 1: return None
    left = [mult - sum(t[i] for t in split) for i, (_, mult) in enumerate(classes(q))]
    return [split + (t,) for t in itertools.product(*(range(min(v, max(R) - 1) + 1) for v in left)) if 2 <= sum(t) <= max(R) - 1]
def fix(enc, x, c, split):
    s, q = c; free = er.layout(s)[3]; start = free; row0 = len(s)
    for i, (_, mult) in enumerate(classes(q)):
        p = 0
        for r, t in enumerate(split):
            enc.cl += [[x[row0 + r][start + j] if p <= j < p + t[i] else -x[row0 + r][start + j]] for j in range(mult)]; p += t[i]
        start += mult
def sname(split): return '/'.join('.'.join(map(str, t)) for t in split)
def write(m, n, e, R, c, path, split=()):
    s, q = c; enc, x = er.build(m, n, e, 0, 0, s, q); top = max(R) + 1; ge = [er.at_least(enc, x[a], top) for a in range(len(s), m)]
    for t in range(4, top + 1):
        enc.card('atmost', [g[t] for g in ge], sum(r >= t for r in R) - sum(len(u) + 1 >= t for u in s)) if sum(r >= t for r in R) > sum(len(u) + 1 >= t for u in s) \
            else enc.cl.extend([-g[t]] for g in ge)
    fix(enc, x, c, split); er.write(m, n, enc, path)
def run(a):
    m, n, e, line, R, c, split, timeout, tmp = a; b = '%s/w%d' % (tmp, os.getpid()); cnf, f1, f2 = b + '.cnf', b + '.p1', b + '.p2'; write(m, n, e, R, c, cnf, split)
    csha = hashlib.sha256(open(cnf, 'rb').read()).hexdigest()
    for f in (f1, f2):
        if os.path.exists(f): os.remove(f)
        os.mkfifo(f)
    ck = subprocess.Popen([BIN + '/cake_lpr', '--CML_HEAP_SIZE=1800', '--CML_STACK_SIZE=300', cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); t0 = time.time()
    so = subprocess.Popen([BIN + '/cadical', '-q', '--unsat', '-t', str(timeout), '--lrat', '--binary=false', cnf, f1], stdout=subprocess.DEVNULL); h = hashlib.sha256(); nb = 0; err = ''
    try:
        with open(f1, 'rb') as x, open(f2, 'wb') as y:
            while True:
                d = x.read(1 << 20)
                if not d: break
                h.update(d); nb += len(d); y.write(d)
    except BrokenPipeError: err = ' checker stopped'; so.kill()
    rc = so.wait(); sec = time.time() - t0; out = ck.communicate()[0].strip().splitlines()
    good = rc == 20 and ck.returncode == 0 and out == [OK] and not err
    return [line, *name(c), sname(split), csha, h.hexdigest(), nb, OK if good else 'NOT CERTIFIED rc=%d%s' % (rc, err), '%.1f' % sec]
def rows(m, n, e):
    p = '%s/rootpair_%d_%d_%d.csv' % (HERE, m, n, e); return list(csv.DictReader(open(p))) if os.path.exists(p) else []
def hash_of(a):
    m, n, e, R, c, split = a
    with tempfile.NamedTemporaryFile(suffix='.cnf') as f: write(m, n, e, R, c, f.name, split); return hashlib.sha256(open(f.name, 'rb').read()).hexdigest()
def leaves(R, c, ok, split=()):
    """verified nodes that together cover the case, or None"""
    if name(c) + (sname(split),) in ok: return [(c, split)]
    ch = children(R, c, split); out = []
    if not ch: return None            # no further leaf row (or nothing to split): uncovered
    for t in ch:
        z = leaves(R, c, ok, t)
        if z is None: return None
        out += z
    return out
def verified(m, n, e, line): return {(r['shape'], r['sizes'], r['split']): r['cnf_sha'] for r in rows(m, n, e) if int(r['pair']) == line and r['verdict'] == OK}
def audit(m, n, e, line, R, C, jobs=1):
    """True iff the recomputed case list is covered by verified nodes whose CNF hashes are reproduced"""
    L = case_list(m, n, e, R, C); ok = verified(m, n, e, line); N = []
    if not L: return False
    for c in L:
        z = leaves(R, c, ok)
        if z is None: return False
        N += z
    with Pool(jobs) as p: return p.map(hash_of, [(m, n, e, R, c, t) for c, t in N]) == [ok[name(c) + (sname(t),)] for c, t in N]
if __name__ == '__main__':
    ap = argparse.ArgumentParser(); [ap.add_argument(x, type=int) for x in ('m', 'n', 'e', 'line')]; ap.add_argument('--jobs', type=int, default=4)
    ap.add_argument('--budgets', default='240,600,1200,1800', help='seconds for a whole case, for one fixed row, two, ...'); ap.add_argument('--audit', action='store_true')
    a = ap.parse_args(); R, C = pairs(a.m, a.n, a.e)[a.line]; L = case_list(a.m, a.n, a.e, R, C); B = list(map(int, a.budgets.split(',')))
    if a.audit: print(a.m, a.n, a.e, 'pair', a.line, len(L), 'cases:', 'PASS' if audit(a.m, a.n, a.e, a.line, R, C, a.jobs) else 'FAIL'); sys.exit()
    p = '%s/rootpair_%d_%d_%d.csv' % (HERE, a.m, a.n, a.e); ok = verified(a.m, a.n, a.e, a.line)
    if not os.path.exists(p): open(p, 'w').write('pair,shape,sizes,split,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    level = [(c, ()) for c in L]; d = 0; stuck = []
    skip = set(map(tuple, csv.reader(open(p + '.open')))) if os.path.exists(p + '.open') else set()      # nodes known to exceed their budget
    with tempfile.TemporaryDirectory(dir=os.environ.get('SCR')) as tmp, Pool(a.jobs) as pool:
        while level:
            level = [(c, t) for c, t in level if leaves(R, c, ok, t) is None]; T = B[min(d, len(B) - 1)]; k = lambda c, t: name(c) + (sname(t),)
            todo = [(c, t) for c, t in level if (str(a.line),) + k(c, t) not in skip]; print('depth', d, 'nodes', len(level), 'to run', len(todo), flush=True)
            for r in pool.imap_unordered(run, [(a.m, a.n, a.e, a.line, R, c, t, T, tmp) for c, t in todo]):
                if r[7] == OK: csv.writer(open(p, 'a'), lineterminator='\n').writerow(r); ok[tuple(r[1:4])] = r[4]
                else: csv.writer(open(p + '.open', 'a'), lineterminator='\n').writerow([str(x) for x in r[:4]]); print('split', r[:4], r[7], flush=True)
            nxt = []
            for c, t in level:
                if k(c, t) in ok: continue
                ch = children(R, c, t)
                if ch: nxt += [(c, u) for u in ch]
                else: stuck.append(k(c, t))
            level = nxt; d += 1
    print(a.m, a.n, a.e, 'pair', a.line, len(L), 'cases,', len(stuck), 'stuck', stuck, 'ALL COVERED' if all(leaves(R, c, ok) for c in L) else 'NOT COVERED', flush=True)
