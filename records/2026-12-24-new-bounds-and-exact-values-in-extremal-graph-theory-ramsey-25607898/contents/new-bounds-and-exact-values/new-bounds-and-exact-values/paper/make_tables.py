#!/usr/bin/env python3
"""Generate every LaTeX table of the paper from the result packages (no hand-typed values).
Usage: python3 make_tables.py RESULTS_DIR"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, re, sys
R = sys.argv[1]; O = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tables')
rd = lambda f: list(csv.DictReader(open(os.path.join(R, f), encoding='utf-8')))
def src(s):
    s = s or ''
    if 'Marshall' in s: return 'Ma'
    if 'Jacklinge' in s: return 'J'
    if '2508' in s: return 'G'
    return '?'
def flow(name, head, rows, k):
    """k side-by-side column groups"""
    w = len(head); n = -(-len(rows)//k); L = []
    for i in range(n):
        c = []
        for j in range(k):
            q = i + j*n; c += list(map(str, rows[q])) if q < len(rows) else ['']*w
        L.append(' & '.join(c) + r'\\')
    s = '\\begin{tabular}{' + '|'.join(['r'*(w-1)+'l' if head[-1]=='src' else 'r'*w]*k) + '}\\toprule\n'
    s += ' & '.join(list(head)*k) + '\\\\\\midrule\n' + '\n'.join(L) + '\n\\bottomrule\\end{tabular}\n'
    open(f'{O}/{name}.tex', 'w').write(s); return len(rows)
N = {}
hg = rd('higher-girth/results.csv'); sy = rd('synthesis-graphs/records.csv')
def best(g):
    d = {}
    for r in hg:
        if r['family']=='ex-girth' and r['girth']==g: d[int(r['n'])] = (int(r['value']), r['previous_best'], src(r['previous_best_source']), r['classification'])
    for r in sy:
        if r['table']==g and int(r['edges']) >= d.get(int(r['n']), (0,))[0]:
            n = int(r['n'])
            if int(r['edges']) == d.get(n,(0,))[0] and r['classification']=='NOT-NEW': continue
            d[n] = (int(r['edges']), r['published_best'], src(r['published_source']), r['classification'])
    return d
SPLIT = {66,120,152,188,190}
for g in '678':
    d = best(g); rows = []
    loop = {int(r['n']): int(r['value']) for r in rd('higher-girth/loop_girth7_published.csv')} if g=='7' else {}
    for n in sorted(d):
        v, p, s, c = d[n]
        if loop.get(n, 0) > int(p or 0): p, s = loop[n], 'L'
        assert v > int(p or 0) or c == 'NOT-NEW', (g, n)
        if c == 'NEW-STRONG': rows.append((f'{n}' + (r'$^\dagger$' if g=='6' and n in SPLIT else ''), rf'\textbf{{{v}}}', p, s))
    N['girth'+g] = flow('girth'+g, ('$n$','new','prev.','src'), rows, 3 if g!='7' else 4)
    N['girth'+g+'_B'] = sum(c=='NEW-WEAK' for *_, c in d.values())
rows, B5 = [], 0
for m in re.finditer(r'^\| (\d+) \| \*\*(\d+)\*\* \| (\d+) \| (.*?) \| \+\d+ \| (NEW-\w+) \|', open(f'{R}/girth5/README.md').read(), re.M):
    if m[5]=='NEW-STRONG': rows.append((m[1], rf'\textbf{{{m[2]}}}', m[3], src(m[4])))
    else: B5 += 1
N['girth5'] = flow('girth5', ('$n$','new','prev.','src'), rows, 3); N['girth5_B'] = B5
Z = {93:(919,918),95:(935,None),96:(944,940)}
for n,(v,_) in Z.items():
    have = [int(r['value']) for r in hg if r['family']=='z2' and int(r['n'])==n] + [int(r['edges']) for r in sy if r['table']=='b6' and int(r['n'])==n]
    assert max(have)==v, (n, have)
N['z2'] = 3
bi = {int(r['n']): (int(r['edges']), r['best_trivial_baseline'], r['classification']) for r in rd('bipartite-girth8/records.csv')}
for r in sy:
    if r['table']=='b8': bi[int(r['n'])] = (int(r['edges']), bi[int(r['n'])][1], r['classification'])
N['b8'] = flow('b8', ('$n$','new','base'), [(n, rf'\textbf{{{v}}}', b) for n,(v,b,c) in sorted(bi.items()) if c=='NEW-STRONG'], 5)
N['b8_B'] = sum(c=='NEW-WEAK' for *_, c in bi.values())
rows = [(f"$(\\{{{r['r']},{r['m']}\\}};{r['g']})$", rf"\textbf{{{r['n_found']}}}", r['best_prior_upper'], r['moore_lower_bound']) for r in rd('biregular-cages/results.csv') if r['classification']=='NEW-STRONG']
N['cages'] = flow('cages', ('parameters','new $\\le$','prev. $\\le$','lower bd.'), rows, 2)
N['cages_B'] = sum(r['classification']=='NEW-WEAK' for r in rd('biregular-cages/results.csv'))
t = open(f'{R}/latin-intercalates/README.md').read()
rows = [(m[1], rf'\textbf{{{m[2]}}}', m[3], m[4]) for m in re.finditer(r'^\| (\d+) \| \*\*(\d+)\*\* \| (\d+) \| [^|]* \| (\d+) \| NEW-STRONG', t, re.M)]
N['latin'] = flow('latin', ('$n$','new $\\ge$','prev. $\\ge$','upper bd.'), rows, 3)
N['diag'] = len(re.findall(r'^\| \d+ \| \*\*\d+\*\* \| \d+ \| [^|]* \| NEW-STRONG', t, re.M))
N['diag_B'] = len(re.findall(r'^\| \d+ \| \*\*\d+\*\* \| \d+ \| [^|]* \| NEW-WEAK', t, re.M))
t = open(f'{R}/nonaveraging-3ap/README.md').read()
rows = [(m[1], rf'\textbf{{{m[2]}}}', m[3]) for m in re.finditer(r'^\| a\((\d+)\) ≤ (\d+) \| (\d+) \| [^|]* \| NEW-STRONG', t, re.M)]
N['nonavg'] = flow('nonavg', ('$m$','new $\\le$','prev. $\\le$'), rows, 4)
import elementary
V = rd('proofs-of-exact-values/values.csv')   # the values proved unconditionally in this version, one row each, with proof, checker and second run
CERT = {'rect8': {(int(r['m']),int(r['n'])) for r in V if r['family']=='girth8'},
        'rect10': {(int(r['m']),int(r['n'])) for r in V if r['family']=='girth10'}, 'rectz': set()}
for nm, f, g in (('rect8','bipartite-girth8-rect',8),('rect10','bipartite-girth10-rect',10),('rectz','zarankiewicz-rect',4)):
    q = rd(f+'/exact_table.csv'); new = [r for r in q if r['new'].startswith('yes')]
    k = lambda r: (int(r['m']), int(r['n']))
    s0, s1, _ = elementary.settled(R, g)
    el = [r for r in new if k(r) in s0]; to = [r for r in new if k(r) in s1]; rest = [r for r in new if k(r) not in s0|s1]
    un = [r for r in rest if k(r) in CERT[nm]]; co = [r for r in rest if k(r) not in CERT[nm]]; assert not any(k(r) in CERT[nm] for r in to)
    fam = {'rect8': 'girth8', 'rect10': 'girth10'}.get(nm); have = {k(r) for r in q}      # proved values outside the published-list table
    un = sorted(un + [{'m': r['m'], 'n': r['n'], 'ex': r['value']} for r in V if r['family'] == fam and k(r) not in have], key=lambda r: (int(r['m'])+int(r['n']), int(r['m'])))
    N[nm] = len(rest); N[nm+'_all'] = len(q)
    for s, l in (('el',el),('to',to),('un',un),('co',co)):
        N[nm+'_'+s] = len(l); open(f'{O}/{nm}_{s}.tex','w').write(', '.join(f"$({r['m']},{r['n']}){{:}}{r['ex']}$" for r in l) + '.\n')
A = ['girth5','girth6','girth7','girth8','z2','cages','latin','diag','nonavg']; N['A'] = sum(N[a] for a in A) + 1  # +1: K_67
N['cond'] = N['rect8_co']+N['rect10_co']+N['rectz_co']; N['unc'] = N['rect8_un']+N['rect10_un']; N['elem'] = N['rect8_el']+N['rect10_el']+N['rectz_el']; N['exact'] = N['unc'] + 2  # + z(20,37;2,2)=137 and R(C4,K_{1,101})=112 (Sections 2 and 3); R(C4,K_{1,102})=113 was found earlier by others
assert N['exact'] == len(V) == 118 and N['rect8_un'] == 61 and N['rect10_un'] == 55 and N['cond'] == 0, N
name = lambda k: ''.join(c for c in k if c.isalpha()) + ''.join('ABCDEFGHIJ'[int(c)] for c in k if c.isdigit())
open(f'{O}/counts.tex','w').write(''.join(rf'\newcommand{{\N{name(k)}}}{{{v}}}'+'\n' for k,v in N.items()))
print(N)
