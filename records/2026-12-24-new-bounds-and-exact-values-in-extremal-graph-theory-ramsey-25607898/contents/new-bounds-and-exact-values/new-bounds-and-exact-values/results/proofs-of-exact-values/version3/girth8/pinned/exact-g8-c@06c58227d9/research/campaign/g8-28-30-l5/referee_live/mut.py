import subprocess,sys
s=open('/home/user/decomposition.ai/research/campaign/g8-28-30-l5/maxlive.py').read()
M={'own deg3 not counted (row)':("sum(x == 3 for x in q) + (deg[i] == 3)","sum(x == 3 for x in q)"),
'own deg4 not counted (col)':(" + (len(T) == 4)) for k, q in T)",") for k, q in T)"),
'need cap max->min':("max((t[c] for t, _ in types), default=0)","min((t[c] for t, _ in types), default=0)"),
'exact without upper':("([-c[q]] if q < len(c) else [])","[]"),
'counter carry clause lost':("add(-x, -b, s); ",""),'counter s->a|x lost':("add(-s, a, x); ",""),'counter s->a|b lost':("add(-s, a, b); ",""),
'four swapped in ccat':("fo[j] if k == 4 else -fo[j], *exact","fo[j] if k == 3 else -fo[j], *exact"),
'selector degree literal lost':("if g is not None: add(-z, g)","pass"),
'row len filter lost':("for T in LO if len(T) == deg[i]]","for T in LO]"),
'atleast q -> q-1':("add(-z, cnt[c][q - 1])","add(-z, cnt[c][max(q - 2, 0)])"),
'skip rule: skip types with need-max':("if any(c not in cnt for c in t): continue","if any(c not in cnt or t[c] == 4 for c in t): continue"),
'n4 cap 4->3 on columns':("deg[i]) for i in range(M)]              #","deg[i]) for i in range(M)]; n4[0] = [one]*4 if deg[0]==4 else n4[0] #"),
'only last column unconstrained':("    for j in range(N):\n        side(j","    for j in range(N - 1):\n        side(j"),
'only last row unconstrained':("    for i in range(M):                                  # element","    for i in range(M - 1):                                  # element"),
'Q call: lists swapped':("if a == v[0]], [pt(f) for a, f in sorted(K) if a != v[0]]","if a != v[0]], [pt(f) for a, f in sorted(K) if a == v[0]]"),
'Q call: ge(4)->ge(3)':(".ge(4) for j",".ge(3) for j")}
for k,(a,b) in M.items():
    assert s.count(a)==1,(k,s.count(a)); f='/tmp/ref_ml/t/m.py'; open(f,'w').write(s.replace(a,b))
    r=subprocess.run([sys.executable,f,'/tmp/ref_ml/research/campaign/audit/lp-referee','plant','5','60'],capture_output=True,text=True); print(k,'|',(r.stdout.strip() or r.stderr.strip()[-80:]),flush=True)
