import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# Independent audit of the UNSAT side of R(K_{2,5},K_{2,8}) = 22.
#
#   python3 src/audit.py coverage            # fast: arithmetic lemmas, nauty cube families, case-tree coverage
#   python3 src/audit.py proofs [--jobs 3] [--fam F1,F2] [--sample K]
#                                            # regenerate every leaf CNF from the generators, compare its sha256
#                                            # with the one recorded at solve time, re-check the stored LRAT proof
#                                            # with cake_lpr; results go to logs/audit_proofs.txt
#   python3 src/audit.py tree                # coverage of the case tree using ONLY logs/audit_proofs.txt
#
# Nothing from the solve-time logs is trusted except (a) which proof file belongs to which leaf and (b) the
# recorded sha256 prefixes, which are compared against freshly regenerated CNFs / the stored proofs.
import sys, os, re, subprocess, hashlib, gzip, shutil, json, itertools, tempfile
from math import comb
from multiprocessing import Pool
ROOT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
sys.path.insert(0, ROOT + '/src')
T = ROOT + '/tools'
GENG = T + '/nauty/geng'
CAKE = T + '/cake_lpr/cake_lpr'
LOG = ROOT + '/logs'
NICE = os.environ.get('NICE', '5')

# ---------------------------------------------------------------- cube families (graph lists from nauty)
import networkx as nx
FAMS = {
  # name : (geng args, filter on degree list, expected count, required lemma conditions checked independently)
  'c11':   (['-d4', '-D4', '11'], lambda d: True, 266),
  'c9':    (['-D3', '9'], lambda d: sum(max(0, 2 - x) for x in d) <= 3, 790),
  'c92':   (['-D3', '9'], lambda d: sum(max(0, 2 - x) for x in d) <= 3, 790),
  'c91':   (['-D3', '9', '12:13'], lambda d: True, 123),
  'ci':    (['-D2', '7'], lambda d: True, 29),
  'cii':   (['-D3', '8'], lambda d: sum(1 for x in d if x == 0) <= 4, 420),
  'cii2':  (['-D3', '8'], lambda d: sum(1 for x in d if x == 0) <= 4, 420),
  'cii1':  (['-D3', '9', '12:13'], lambda d: True, 123),
  'ciii1': (['-D3', '9', '12:13'], lambda d: True, 123),
  'ciiiA': (['-D4', '10', '19:20'], lambda d: sum(4 - x for x in d) <= 2, 906),
  'c98':   (['-D2', '8'], lambda d: True, 46),
  'ciia':  (['-D2', '8'], lambda d: True, 46),
  'ciib':  (['-D3', '8'], lambda d: sum(1 for x in d if x == 0) <= 4, 420),
}
_glist = {}
def graphs(f):
    if f not in _glist:
        a, filt, cnt = FAMS[f]
        gs = subprocess.run([GENG, '-q'] + a, capture_output=True, text=True).stdout.split()
        _glist[f] = [s for s in gs if filt([d for _, d in nx.from_graph6_bytes(s.encode()).degree()])]
    return _glist[f]

def lemma_condition(f, G):
    """the condition the case lemma proves for G_B[N(0)], restated independently of FAMS filters"""
    d = [x for _, x in G.degree()]; n = G.number_of_nodes(); m = G.number_of_edges()
    if f == 'c11':  return n == 11 and all(x == 4 for x in d)                                   # Lemma F
    if f in ('c9', 'c92'): return n == 9 and max(d) <= 3 and sum(max(0, 2 - x) for x in d) <= 3  # Lemma G
    if f in ('c91', 'cii1', 'ciii1'): return n == 9 and max(d) <= 3 and m in (12, 13)            # Lemma M
    if f == 'ci':   return n == 7 and max(d) <= 2                                               # Lemma J
    if f in ('c98', 'ciia'): return n == 8 and max(d) <= 2                                    # lambda_x <= d_x - 7 <= 2
    if f in ('cii', 'cii2', 'ciib'): return n == 8 and max(d) <= 3 and d.count(0) <= 4                   # Lemma L
    if f == 'ciiiA': return n == 10 and max(d) <= 4 and sum(4 - x for x in d) <= 2                # Lemma K (iii-A)
    raise ValueError(f)

def check_family(f, exhaustive=False):
    gs = graphs(f); _, _, cnt = FAMS[f]
    assert len(gs) == cnt, (f, len(gs), cnt)
    Gs = [nx.from_graph6_bytes(s.encode()) for s in gs]
    assert all(lemma_condition(f, G) for G in Gs), f
    # pairwise non-isomorphic (not needed for soundness, only for counting)
    # completeness: every graph on n vertices satisfying the lemma condition is isomorphic to a listed one.
    # Independent check by full enumeration of all graphs on n vertices (geng without degree bounds) for n <= 9.
    n = Gs[0].number_of_nodes()
    if exhaustive and n <= 9:
        allg = subprocess.run([GENG, '-q', str(n)], capture_output=True, text=True).stdout.split()
        sat = [s for s in allg if lemma_condition(f, nx.from_graph6_bytes(s.encode()))]
        # compare isomorphism classes through nauty canonical labelling (labelg)
        lab = lambda L: sorted(subprocess.run([T + '/nauty/labelg', '-q'], input='\n'.join(L) + '\n',
                                              capture_output=True, text=True).stdout.split())
        A, B = lab(sat), lab(gs)
        assert len(set(B)) == len(B) == cnt, (f, 'listed graphs not pairwise non-isomorphic')
        assert A == B, (f, 'exhaustive enumeration differs', len(A), len(B))
        return 'exhaustive-ok (%d graphs on %d vertices scanned)' % (len(allg), n)
    if exhaustive and f == 'ciiiA':
        # independent cross-check: all graphs on 10 vertices with 19..20 edges (no degree bound given to geng)
        allg = subprocess.run([GENG, '-q', '10', '19:20'], capture_output=True, text=True).stdout.split()
        pairs = [(i, j) for j in range(10) for i in range(j)]
        def degs(s):
            bits = ''.join(format(ord(ch) - 63, '06b') for ch in s[1:])
            d = [0] * 10
            for b, (i, j) in zip(bits, pairs):
                if b == '1': d[i] += 1; d[j] += 1
            return d
        sat = [s for s in allg if (lambda d: max(d) <= 4 and sum(4 - x for x in d) <= 2)(degs(s))]
        lab = lambda L: sorted(subprocess.run([T + '/nauty/labelg', '-q'], input='\n'.join(L) + '\n',
                                              capture_output=True, text=True).stdout.split())
        A, B = lab(sat), lab(gs)
        assert len(set(B)) == len(B) == cnt and A == B, (f, len(A), len(B))
        return 'exhaustive-ok (%d graphs on 10 vertices with 19-20 edges scanned)' % len(allg)
    return 'ok'

# ---------------------------------------------------------------- leaf CNF regeneration
import cubegen
_bases = {}
def runner_base(c, use4):
    key = (c, use4)
    if key not in _bases:
        if use4: cubegen.USE4.add(c)
        else: cubegen.USE4.discard(c)
        e, D = cubegen.base(c)
        body = ('\n'.join(' '.join(map(str, cl)) + ' 0' for cl in e.cls) + '\n').encode()
        _bases[key] = (e, D, body)
    return _bases[key]

def runner_cnf(c, k, use4, extra_units=()):
    """exact bytes written by src/runner.py (and src/split_runner.py when extra_units given)"""
    e, D, body = runner_base(c, use4)
    s = graphs('c' + c if not c.startswith('c') else c)[k]
    G = nx.from_graph6_bytes(s.encode())
    Es = {(min(x, y), max(x, y)) for x, y in G.edges()}
    units = [(-e.x(i + 1, j + 1) if (i, j) in Es else e.x(i + 1, j + 1)) for i in range(D) for j in range(i + 1, D)]
    units += list(extra_units)
    hdr = 'c cube case %s H=%s\np cnf %d %d\n' % (c, s, e.pool.top, len(e.cls) + len(units))
    return hdr.encode() + body + ''.join('%d 0\n' % u for u in units).encode()

_c9 = None
def c9_cnf(k):
    global _c9
    import cube9
    if _c9 is None:
        e = cube9.base(); _c9 = (e, ('\n'.join(' '.join(map(str, c)) + ' 0' for c in e.cls) + '\n').encode())
    e, body = _c9; s = graphs('c9')[k]; D = 9
    G = nx.from_graph6_bytes(s.encode()); Es = {(min(a, b), max(a, b)) for a, b in G.edges()}
    units = [(-e.x(i + 1, j + 1) if (i, j) in Es else e.x(i + 1, j + 1)) for i in range(D) for j in range(i + 1, D)]
    return ('c cube H=%s\np cnf %d %d\n' % (s, e.pool.top, len(e.cls) + len(units))).encode() + body + \
           ''.join('%d 0\n' % u for u in units).encode()

def c11_cnf(k):
    import cube11
    e = cube11.build(graphs('c11')[k])
    return ('p cnf %d %d\n' % (e.pool.top, len(e.cls))).encode() + \
           ''.join(' '.join(map(str, c)) + ' 0\n' for c in e.cls).encode()

def iiiB_cnf(k, t):
    import gen_iiiB_cubes as g
    e = g.build(k, g.DEFS[t])
    return ('p cnf %d %d\n' % (e.pool.top, len(e.cls))).encode() + \
           ''.join(' '.join(map(str, c)) + ' 0\n' for c in e.cls).encode()

# ---------------------------------------------------------------- solve-time records
RES = {  # result file -> proof dir
  'res11.txt': 'proofs11', 'res9.txt': 'proofs9', 'res91.txt': 'work_91', 'res91x.txt': 'work_91x',
  'res92a.txt': 'work_92a', 'res92b.txt': 'work_92b', 'res92c.txt': 'work_92c', 'res98.txt': 'work_98', 'res_iia.txt': 'work_iia', 'res_iib.txt': 'work_iib', 'res92x.txt': 'work_92x',
  'res_i.txt': 'work_i', 'res_ii.txt': 'work_ii', 'res_ii4.txt': 'work_ii4', 'test_ii4.txt': 'work_ii4',
  'res_ii1.txt': 'work_ii1', 'res_ii1x.txt': 'work_ii1x', 'res_ii2.txt': 'work_ii2', 'res_ii2b.txt': 'work_ii2b', 'res_ii2x.txt': 'work_ii2x', 'res_iix.txt': 'work_iix',
  'res_iii1.txt': 'work_iii1', 'res_iiiA.txt': 'work_iiiA', 'res_iiiAx.txt': 'work_iiiAx',
  'res_iiiB2.txt': 'proofs_iiiB2', 'res_iiiBx.txt': 'work_iiiBx', 'res_split.txt': 'work_split',
}
def records():
    """leaf name -> list of (proof path, proof sha16, cnf sha16 or None) for entries recorded as verified"""
    R = {}
    for rf, pd in RES.items():
        p = os.path.join(LOG, rf)
        if not os.path.exists(p): continue
        for l in open(p):
            if 's UNSATISFIABLE' not in l or 's VERIFIED UNSAT' not in l: continue
            nm = l.split()[0]
            m = re.search(r'proof_sha256_16=(\w+)', l) or re.search(r' sha256_16=(\w+)', l)
            c = re.search(r'cnf_sha256_16=(\w+)', l)
            R.setdefault(nm, []).append((os.path.join(ROOT, pd, nm + '.lrat.gz'), m.group(1), c.group(1) if c else None))
    return R

def leaf_parse(nm):
    """name -> (generator kind, args)"""
    m = re.match(r'c(11|9)_(\d+)$', nm)
    if m: return ('c' + m.group(1), int(m.group(2)), ())
    m = re.match(r'iiiB_k(\d)_d(\d)$', nm)
    if m: return ('iiiB', (int(m.group(1)), int(m.group(2))), ())
    m = re.match(r'c([a-zA-Z0-9]+?)_(\d+)((?:_s\d+)*)$', nm)
    if m:
        units = (); cur = 'c%s_%s' % (m.group(1), m.group(2))
        for j in re.findall(r'_s(\d+)', m.group(3)):      # nested local splits: concatenate branch units
            units += tuple(SPLITS[cur][int(j)]); cur += '_s' + j
        return ('runner:' + m.group(1), int(m.group(2)), units)
    raise ValueError(nm)

def gen_leaf(nm, want_sha):
    kind, k, units = leaf_parse(nm)
    if kind == 'c11': return [c11_cnf(k)]
    if kind == 'c9': return [c9_cnf(k)]
    if kind == 'iiiB': return [iiiB_cnf(*k)]
    c = kind.split(':')[1]
    out = []
    for use4 in (True, False):   # the solve logs record which by the CNF hash; produce both, caller picks
        out.append(runner_cnf(c, k, use4, units))
        if want_sha and hashlib.sha256(out[-1]).hexdigest()[:16] == want_sha: return [out[-1]]
    return out

# ---------------------------------------------------------------- local case splits of hard leaves
# A split of leaf L is a list of branches, each a tuple of extra unit literals (DIMACS) added to L's CNF.
# Coverage is checked by machine: every assignment to the branch variables satisfies some branch.
SPLITS = {}
SPLITFILE = os.path.join(ROOT, 'notes', 'splits.json')
if os.path.exists(SPLITFILE):
    SPLITS = {k: [tuple(b) for b in v] for k, v in json.load(open(SPLITFILE)).items()}
def split_covers(branches):
    vs = sorted({abs(l) for b in branches for l in b})
    assert len(vs) <= 24
    for bits in itertools.product((False, True), repeat=len(vs)):
        a = dict(zip(vs, bits))
        if not any(all(a[abs(l)] == (l > 0) for l in b) for b in branches): return False
    return True

# ---------------------------------------------------------------- the case tree
def required_leaves():
    """list of (description, [alternatives]) where each alternative is a list of leaf names that together cover
    the case (a leaf with a recorded split may be replaced by all of its branches)."""
    req = []
    for i in range(266): req.append(('Delta=11 cube %d' % i, [['c11_%03d' % i]]))
    all98 = ['c98_%04d' % j for j in range(46)]          # re-cover of all of (9-2) by a degree-8 vertex 0
    for i in range(790): req.append(('Delta=9 (9-2) cube %d' % i, [['c9_%03d' % i], ['c92_%04d' % i], all98]))
    for i in range(123): req.append(('Delta=9 (9-1) cube %d' % i, [['c91_%04d' % i]]))
    for i in range(29): req.append(('Delta=10 delta=7 cube %d' % i, [['ci_%04d' % i]]))
    allia = ['ciia_%04d' % j for j in range(46)]         # (ii-alpha)
    for i in range(420): req.append(('Delta=10 delta=8 cube %d' % i, [['cii_%04d' % i], ['cii2_%04d' % i], ['ciib_%04d' % i] + allia]))
    for i in range(123): req.append(('Delta=10 delta=8 (ii-1) cube %d' % i, [['cii1_%04d' % i]]))
    for i in range(123): req.append(('Delta=10 delta=9 (iii-1) cube %d' % i, [['ciii1_%04d' % i]]))
    for i in range(906): req.append(('Delta=10 delta=9 (iii-2,A) cube %d' % i, [['ciiiA_%04d' % i]]))
    for k in (2, 4, 6):
        for t in range(8): req.append(('Delta=10 delta=9 (iii-2,B) k=%d defs=%d' % (k, t), [['iiiB_k%d_d%d' % (k, t)]]))
    return req

def leaf_ok(nm, ok):
    if ok.get(nm): return True
    if nm in SPLITS:   # recursive: a split leaf is covered when every branch is (branches may be split again)
        return split_covers(SPLITS[nm]) and all(leaf_ok('%s_s%d' % (nm, j), ok) for j in range(len(SPLITS[nm])))
    return False

def tree(ok):
    req = required_leaves(); miss = []
    for desc, alts in req:
        if not any(all(leaf_ok(nm, ok) for nm in alt) for alt in alts): miss.append((desc, alts))
    return req, miss

# ---------------------------------------------------------------- arithmetic lemmas
def coverage():
    print('== Lemma C (degree range [7,11])')
    for d in range(12, 22): assert d * comb(d - 5, 2) + (21 - d) * comb(d - 4, 2) > 7 * comb(d, 2)
    for r in range(15, 22): assert r * comb(r - 8, 2) + (21 - r) * comb(r - 7, 2) > 4 * comb(r, 2)
    print('   ok')
    print('== Lemma E (186 <= S <= 212) and Delta in {9,10,11}')
    def minC(S, n=22):
        q, rm = divmod(S, n); return rm * comb(q + 1, 2) + (n - rm) * comb(q, 2)
    okS = [S for S in range(0, 463) if minC(S) <= 924 and minC(S) <= 20 * S - 3003]
    assert min(S for S in okS if S % 2 == 0) == 186 and max(okS) == 212, okS
    assert 186 > 22 * 8   # so Delta >= 9; Delta <= 11 by Lemma C
    print('   S range', min(okS), max(okS), 'ok')
    print('== Lemma B right sides d^2-18d+84:', {d: d * d - 18 * d + 84 for d in range(7, 12)})
    print('== Lemma G: degree 7 impossible when Delta = 9: 14 non-nbrs each penalty >= 17-7-9 = 1 > 7?', 14 * 1 > 7)
    print('== top-level case split: Delta in {9,10,11}; Delta = 10 split by delta in {7,8,9}; (iii) split (iii-1)/(iii-2)')
    print('   (iii-2) split (A)/(B); (B): k=#deg-10 vertices even (S = 198 + k) and 1 <= k <= 6 -> k in {2,4,6}')
    assert [k for k in range(1, 7) if (198 + k) % 2 == 0] == [2, 4, 6]
    # partitions of delta_N in {0,2,4} into parts <= 4 (multisets of positive deficits)
    def parts(n, mx):
        if n == 0: yield (); return
        for p in range(min(n, mx), 0, -1):
            for r in parts(n - p, p): yield (p,) + r
    P = sorted(set(q for dn in (0, 2, 4) for q in parts(dn, 4)))
    import gen_iiiB_cubes as g
    assert sorted(tuple(sorted(x, reverse=True)) for x in g.DEFS) == P, (P, g.DEFS)
    print('   (iii-B) deficit multisets', P, 'match DEFS ok')
    print('== cube families (nauty geng; lemma condition re-checked; exhaustive enumeration for n <= 9)')
    for f in FAMS:
        print('  ', f, check_family(f, exhaustive=True))
    print('== local splits (notes/splits.json): every assignment covered')
    for L, br in SPLITS.items():
        assert split_covers(br), L
        print('  ', L, len(br), 'branches ok')

# ---------------------------------------------------------------- proof re-checking
def check_one(args):
    nm, cnfs, prf, psha, csha, tmp = args
    out = {'name': nm}
    shas = [hashlib.sha256(c).hexdigest() for c in cnfs]
    pick = [i for i, s in enumerate(shas) if csha is None or s[:16] == csha]
    out['cnf_sha256'] = shas[pick[0]] if pick else None
    out['cnf_sha_match'] = bool(pick) if csha else None
    if not pick: out['status'] = 'CNF-SHA-MISMATCH'; return out
    if not os.path.exists(prf): out['status'] = 'NO-PROOF'; return out
    cf = os.path.join(tmp, nm + '.cnf'); pf = os.path.join(tmp, nm + '.lrat')
    open(cf, 'wb').write(cnfs[pick[0]])
    h = hashlib.sha256()
    with gzip.open(prf, 'rb') as fi, open(pf, 'wb') as fo:
        while True:
            b = fi.read(1 << 22)
            if not b: break
            h.update(b); fo.write(b)
    out['proof_sha_match'] = h.hexdigest()[:16] == psha
    r = subprocess.run([ROOT + '/src/cake.sh', cf, pf], capture_output=True, text=True).stdout   # flock-serialised cake_lpr
    out['cake'] = r.strip().replace('\n', ' ')
    os.remove(cf); os.remove(pf)
    out['status'] = 'OK' if ('s VERIFIED UNSAT' in r and out['proof_sha_match']) else 'FAIL'
    return out

def proofs(jobs=3, fams=None, sample=None, maxbytes=None):
    R = records(); done = {}
    outp = os.path.join(LOG, 'audit_proofs.txt')
    if os.path.exists(outp):
        for l in open(outp):
            d = json.loads(l); done[d['name']] = d
    tmp = tempfile.mkdtemp(prefix='audit_', dir=ROOT)
    need = sorted({nm for _, alts in required_leaves() for alt in alts for nm in alt})
    need += ['%s_s%d' % (L, j) for L in SPLITS for j in range(len(SPLITS[L]))]
    todo = []
    for nm in need:
        if nm not in R: continue
        if fams and not any(nm.startswith(f + '_') for f in fams): continue
        if done.get(nm, {}).get('status') == 'OK': continue
        if maxbytes:
            cand = [c for c in R[nm] if os.path.exists(c[0])]
            if cand and os.path.getsize(cand[0][0]) > maxbytes: continue
        todo.append(nm)
    if os.environ.get('AUDIT_LIST'):
        lst = [l.strip() for l in open(os.environ['AUDIT_LIST']) if l.strip()]
        todo = [nm for nm in lst if nm in R and done.get(nm, {}).get('status') != 'OK']
    if sample: todo = todo[::max(1, len(todo) // sample)][:sample]
    print('to check:', len(todo))
    def tasks():
        for nm in todo:
            prf, psha, csha = R[nm][-1]
            for cand in R[nm]:        # prefer a record whose proof file exists
                if os.path.exists(cand[0]): prf, psha, csha = cand; break
            yield (nm, gen_leaf(nm, csha), prf, psha, csha, tmp)
    with Pool(jobs) as pool, open(outp, 'a') as fo:
        for d in pool.imap(check_one, tasks()):
            fo.write(json.dumps(d) + '\n'); fo.flush()
            if d['status'] != 'OK': print('!!', d)
    shutil.rmtree(tmp, ignore_errors=True)

def tree_from_audit():
    ok = {}
    p = os.path.join(LOG, 'audit_proofs.txt')
    if os.path.exists(p):
        for l in open(p):
            d = json.loads(l)
            if d['status'] == 'OK': ok[d['name']] = True
    req, miss = tree(ok)
    print('case-tree leaves required: %d groups; covered by re-checked proofs: %d; missing: %d' % (len(req), len(req) - len(miss), len(miss)))
    for desc, alts in miss[:50]: print('   missing', desc, alts)
    print('ALL CASES COVERED (R(K_{2,5},K_{2,8}) = 22):', not miss)
    return not miss

def cnfsha():
    """fast mode: regenerate every leaf CNF of the case tree and compare with the sha256 recorded at solve time
    (c11 leaves, whose solve log has no CNF hash, are compared with the stored CNF files in cubes11/)."""
    R = records(); bad = []; n = 0
    need = sorted({nm for _, alts in required_leaves() for alt in alts for nm in alt})
    need += ['%s_s%d' % (L, j) for L in SPLITS for j in range(len(SPLITS[L]))]
    out = open(os.path.join(LOG, 'audit_cnfsha.txt'), 'w')
    for nm in need:
        if nm not in R: continue
        ok = False
        for prf, psha, csha in R[nm]:
            if csha is None:
                c = gen_leaf(nm, None)[0]; f = os.path.join(ROOT, 'cubes11', nm + '.cnf')
                if os.path.exists(f): ok = open(f, 'rb').read() == c
                else: ok = os.path.exists(f + '.gz') and gzip.open(f + '.gz', 'rb').read() == c   # cubes11/ gzipped to save disk
                h = hashlib.sha256(c).hexdigest()
            else:
                cs = gen_leaf(nm, csha); h = hashlib.sha256(cs[0]).hexdigest(); ok = h[:16] == csha
            if ok: break
        n += 1; out.write('%s %s %s\n' % (nm, h, 'MATCH' if ok else 'MISMATCH'))
        if not ok: bad.append(nm)
    print('regenerated %d leaf CNFs; sha mismatches: %d %s' % (n, len(bad), bad[:20]))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'coverage': coverage()
    elif cmd == 'proofs':
        a = sys.argv[2:]; jobs = 3; fams = None; sample = None
        if '--jobs' in a: jobs = int(a[a.index('--jobs') + 1])
        if '--fam' in a: fams = a[a.index('--fam') + 1].split(',')
        if '--sample' in a: sample = int(a[a.index('--sample') + 1])
        maxb = int(a[a.index('--maxgz') + 1]) if '--maxgz' in a else None
        proofs(jobs, fams, sample, maxb)
    elif cmd == 'tree': tree_from_audit()
    elif cmd == 'cnfsha': cnfsha()
    elif cmd == 'logtree':   # coverage according to the solve logs (not re-checked)
        ok = {nm: True for nm in records()}
        req, miss = tree(ok)
        import collections
        tot = collections.Counter(d.split(' cube')[0].split(' k=')[0] for d, _ in req)
        mis = collections.Counter(d.split(' cube')[0].split(' k=')[0] for d, _ in miss)
        for k in tot: print('  %-40s groups %4d  covered %4d  missing %4d' % (k, tot[k], tot[k] - mis[k], mis[k]))
        print('groups %d, missing %d' % (len(req), len(miss)))
        for desc, alts in miss: print('   missing', desc, alts)
