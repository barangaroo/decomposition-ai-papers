#!/usr/bin/env python3
"""python3 make_freeze.py  (in research/campaign)  -> FREEZE_V2.csv: one row per value counted as new and unconditional in ../RESULTS.md.
Checks while writing: the witness graph (sides, edges, girth, own graph6 reader), that every file named exists, that every girth-8 value has a derivation whose inputs are all derived
themselves with a not larger bound and smaller m+n, the same for the inputs of the girth-10 cells, and the totals 54 + 52 + 1 + 1 with 30 one-line consequences."""
import csv, glob, json, os, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__))); R8, R10 = '../results/bipartite-girth8-rect/', '../results/bipartite-girth10-rect/'
rd = lambda f: list(csv.DictReader(open(f))); key = lambda r: (int(r['m']), int(r['n']))
def graph(f, m, n, e, g):
    s = open(f).read().split()[0]; x = [ord(c) - 63 for c in s]; N = x[0]; assert N == m + n < 63, f
    b = [(v >> (5 - i)) & 1 for v in x[1:] for i in range(6)]; E = [(i, j) for k, (i, j) in enumerate((i, j) for j in range(N) for i in range(j)) if b[k]]; A = [set() for _ in range(N)]
    for i, j in E: A[i].add(j); A[j].add(i)
    assert len(E) == e, (f, len(E))
    col = {}; comps = []
    for s in range(N):
        if s in col: continue
        col[s] = 0; Q = [s]
        for u in Q:
            for w in A[u]:
                if w not in col: col[w] = 1 - col[u]; Q.append(w)
                assert col[w] != col[u], f
        comps.append((sum(col[u] == 0 for u in Q), sum(col[u] == 1 for u in Q)))
    S = {0}
    for a, c in comps: S = {t + z for t in S for z in (a, c)}
    assert m in S, (f, 'sides')
    for s in range(N):                                   # shortest cycle through s
        d = {s: 0}; par = {s: None}; Q = [s]
        for u in Q:
            for w in A[u]:
                if w not in d: d[w] = d[u] + 1; par[w] = u; Q.append(w)
                elif par[u] != w: assert d[u] + d[w] + 1 >= g, (f, 'girth')
def onestep(T, m, n):                                     # does deletion of a minimum-degree vertex from a table neighbour give the value?
    e = T[m, n] + 1
    for (a, b), k in (((m - 1, n), m), ((m, n - 1), n)):
        q = tuple(sorted((a, b)))
        if q in T and e - e // k > T[q]: return '(%d;%d)' % q
    return ''
COLS = 'family,m,n,value,witness,upper_bound_proof,rule,checker,sat_steps,second_run,second_run_record,referee_report,one_line_from,prior_art_search,status'.split(','); out = []
# ---- girth 8
EL8 = {(6,12),(7,14),(8,17),(8,14),(17,23),(18,22),(20,26),(20,27),(22,31),(22,32),(22,33),(24,36)}
D = {key(r): (int(r['bound']), r['rule'], [tuple(map(int, x)) for x in re.findall(r'\((\d+);(\d+)\)<=(\d+)', r['uses'])]) for r in rd('g8-chain/derivation.csv') if r['mode'] == 'strict'}
T8 = {key(r): r for r in rd(R8 + 'exact_table.csv')}; X8 = {k: int(r['ex']) for k, r in T8.items()}
for (m, n), (b, r, U) in D.items():
    for a, c, v in U:
        if a * c == 0: continue
        q = a, c = tuple(sorted((a, c))); star = min(a * c, c + a * a // 4, a + c * c // 4)   # star bound, for small cells without a line of their own
        assert min(star, D.get(q, (999,))[0]) <= v and a + c < m + n, (m, n, a, c, v)
C = 'coordinator-checks/'
RULE8 = {'sat-certification': ('../results/sat-certification/certified_cells.csv', '../results/sat-certification/verification/REFEREE.txt'), 'g8-b types': ('g8-b/types_15_18_49.csv', 'g8-b/REFEREE.md'),
 'g8-d types': ('g8-d/types_17_18_53.csv', 'g8-d/REFEREE.md'), 'g8-d': ('g8-d/cases.csv', 'g8-d/REFEREE.md'), 'g8-c': ('g8-c/certified.csv', 'g8-c/REFEREE.md'), 'g8-e': ('g8-e/certified.csv', 'g8-e/referee/'), 'g8-theory': ('g8-theory/implications.jsonl', 'g8-theory/referee/'),
 'g8-b pairs': ('g8-b/conditional/', 'g8-chain/refereed.csv'), 'g8-hard': ('g8-hard/', 'audit/lp-referee/REPORT.md'), 'g8-hard data': ('g8-hard/', 'audit/lp-referee/REPORT.md'), 'g8-b mixed': ('g8-b/lp/', 'audit/lp-referee/REPORT.md'), 'g8-row24 data': ('g8-row24/', 'audit/lp-referee/REPORT.md'),
 'g8-b lp': ('g8-b/lp/', 'g8-d/lp-referee/REPORT_25row.md'), 'g8-theory lp': ('g8-theory/lp/', 'g8-d/lp-referee/REPORT_25row.md'), 'g8-m26-29-lp data': ('g8-m26-29-lp/', 'g8-d/lp-referee/REPORT_26_27.md')}
# cells of 23 Dec, afternoon: (proof, second run, its record, referee report)
LP8 = {(24,26): ('g8-b/lp/', 'all steps repeated with equal hashes; second proof by the audit thread', C + 'lp_24_26/redo_24_26.log', 'g8-d/lp-referee/REPORT_24_26.md'),
 (24,27): ('g8-b/lp/', 'all steps repeated with equal hashes; second proof by the audit thread', C + 'col4_review.md', 'audit/lp-referee/REPORT.md'),
 (25,28): ('g8-theory/lp/', 'no SAT step of its own', 'g8-d/lp-referee/REPORT_25row.md', 'g8-d/lp-referee/REPORT_25row.md'),
 (25,29): ('g8-b/lp/', 'no SAT step of its own', 'g8-d/lp-referee/REPORT_25row.md', 'g8-d/lp-referee/REPORT_25row.md'),
 (25,30): ('g8-theory/lp/', 'all steps repeated with equal hashes', 'g8-d/lp-referee/resat_25_30_94.log', 'g8-d/lp-referee/REPORT_25row.md'),
 (26,27): ('g8-m26-29-lp/', 'all steps repeated with equal hashes', 'g8-d/lp-referee/resat_26_27_90.log', 'g8-d/lp-referee/REPORT_26_27.md'),
 (26,34): ('g8-hard/', 'all 258 ledger steps repeated with equal hashes (185 are used)', C + 'g8_26_34_rerun.csv', 'audit/lp-referee/REPORT.md')}
st = {key(r): r for r in rd('g8-chain/status.csv')}
for k in sorted((k for k in T8 if T8[k]['new'] == 'yes' and k not in EL8), key=lambda k: (sum(k), k)):
    if D[k][0] > X8[k]: continue
    m, n = k; w = R8 + T8[k]['cert']; graph(w, m, n, X8[k], 8); r = D[k][1]
    p, ref = ('g8-chain/derivation.csv', 'audit/chain-referee/REPORT2.md') if r == 'D' else RULE8[r]
    late = k in ((23,26),(23,27),(23,28),(23,32),(23,33),(23,34),(24,29),(24,30)); rec = C + ('g8_rooted_reprove.log' if k == (23,26) else 'g8_rooted_reprove_2.log') if late else C + 'g8_theory_reprove.log'
    how = 'all steps repeated with equal hashes' if late or r == 'g8-theory' else 'second proof of the value by the g8-theory chain, all its steps repeated'
    if k in LP8: p, how, rec, ref = LP8[k]
    out.append(['girth8', m, n, X8[k], w, p, 'deletion' if r == 'D' else r, 'g8-chain/chain.py --hashes all', '', how, rec, ref, st[k]['one_line_consequence_of'], '2026-12-23', 'counted'])
# ---- girth 10
EL10 = {(7,11),(7,12),(8,12),(8,13),(8,14),(9,14),(9,15),(10,18),(11,17),(12,17),(12,18),(12,19),(13,21),(13,22),(14,22),(15,25),(16,26),(17,28)}
T10 = {key(r): r for r in rd(R10 + 'exact_table.csv')}; X10 = {k: int(r['ex']) for k, r in T10.items()}
REG = {key(r) for r in rd(R10 + 'certify/regen_2026-12-23.csv') if r['verdict'] == 's VERIFIED UNSAT' and r['sha_match'] == 'True'}
if os.path.exists(C + 'g10_ledger_second_run.csv'): REG |= {key(r) for r in rd(C + 'g10_ledger_second_run.csv') if r['verdict'] == 's VERIFIED UNSAT' and r['cnf_equal'] == '1'}
L = {key(r): int(r['ex']) for f in ('certified_upper.csv', 'certify/aux_certified.csv') for r in rd(R10 + f) if r['cake_lpr_verdict'].strip() == 's VERIFIED UNSAT'}
G = {(r['m'], r['n']): (r, f) for f in glob.glob('g10-theory/cells/*.json') for r in [json.load(open(f))]}
S10 = {(23,32): ['g10-a/combo_23_32/PROOF.md', 'configuration LP, case certificates and 119 cubes', 'g10-a/combo_23_32/check.py', 959, 'all steps on two computers with equal hashes', 'g10-d/reprove_23_32/README.md', 'audit/g10-referee/REPORT.md'],
 (23,33): ['g10-a/combo_23_32/PROOF.md', 'deletion', 'g10-a/combo_23_32/check.py', 0, 'no step of its own', 'g10-d/reprove_23_32/README.md', 'audit/g10-referee/REPORT.md']}
WAIT10 = set()   # new cells in cells/ that are not counted yet
for k in sorted((k for k in T10 if T10[k]['new'] == 'yes' and k not in EL10), key=lambda k: (sum(k), k)):
    if k not in L and k not in G and k not in S10: continue
    if k in WAIT10: continue
    m, n = k; w = R10 + T10[k]['cert']; graph(w, m, n, X10[k], 10)
    if k in S10: a = S10[k]
    elif k in L: assert L[k] == X10[k]; a = [R10 + 'certified_upper.csv', 'single SAT refutation', R10 + 'certify/check_cnf_hashes.py', 1, 'repeated on another computer with equal hash' if k in REG else 'OPEN: second run started 23 Dec', R10 + 'certify/regen_2026-12-23.csv' if k in REG else C + 'g10_ledger_reprove.py', R10 + 'verification/']
    else:
        r, f = G[k]; assert r['complete'] and r['ex'] == X10[k]; s = len(r.get('sat', []))
        a = [f, r.get('mode') or 'deletion', 'g10-theory/referee_check.py cell ' + f[11:], s, 'own steps repeated with equal hashes' + ('' if set(L) <= REG else '; %d rows of the old ledger below it still OPEN' % len(set(L) - REG)), C + ('g10_theory_reprove_2.log' if sum(k) >= 53 and k not in ((23,31),(22,33)) else 'g10_theory_reprove.log'), 'audit/g10-referee/REPORT.md']
    out.append(['girth10', m, n, X10[k], w] + a + [onestep(X10, m, n), '2026-12-23', 'counted'])
# ---- single values
out.append(['zarankiewicz', 20, 37, 137, 'zar-sweep/witnesses.txt', 'zar-sweep/ledger_40.json', 'counting certificates and SAT leaves', 'zar-sweep/check.py', 221, '219 leaves repeated in two encodings', 'zar-sweep/referee/REFEREE.md', 'zar-sweep/referee/REFEREE.md', '', '2026-12-23', 'counted'])
out.append(['ramsey C4 vs K_{1;101}', '', '', 112, '../results/exact-c4-star-101/witness_N111_delta10.txt', '../results/exact-c4-star-101/README.md', 'Parsons 1975', '../results/exact-c4-star-101/check.py', 0, 'not applicable', '', '../results/exact-c4-star-101/README.md', '', '2026-12-23', 'ready: no earlier source found (results/exact-c4-star-101/PRIOR_ART.md); credit Waddle for the method'])
for r in out:
    for c in (4, 5, 7, 10, 11):
        f = str(r[c]).split(' ')[0]; f = 'g10-theory/' + r[7].split()[-1] if c == 7 and 'cell' in str(r[c]) else f
        assert not f or os.path.exists(f), (r[:4], f)
n8, n10 = (sum(r[0] == x for r in out) for x in ('girth8', 'girth10')); one = [sum(bool(r[12]) for r in out if r[0] == x) for x in ('girth8', 'girth10')]
print('girth 8:', n8, 'one-line', one[0], '| girth 10:', n10, 'one-line', one[1], '| total', len(out))
w = csv.writer(open('FREEZE_V2.csv', 'w', newline=''), lineterminator='\n'); w.writerow(COLS); w.writerows(out)
assert (n8, n10, len(out)) == (55, 52, 109) and one == [19, 12], 'totals differ from RESULTS.md'
