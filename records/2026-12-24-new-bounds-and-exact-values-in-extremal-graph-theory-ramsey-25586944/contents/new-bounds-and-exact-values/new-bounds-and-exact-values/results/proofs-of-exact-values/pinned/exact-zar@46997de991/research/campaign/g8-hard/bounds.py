"""Upper bounds U(a,b) for ex(a,b;{C4,C6}) used as HYPOTHESES.  Values of exact_table.csv (and (15,21)<=53) are taken as inputs, closed under
min-degree deletion; a<=2 is trivial.  core(m,n) lists the inputs that deletion does not already give, among cells inside (m,n)."""
import os
HERE=os.path.dirname(os.path.abspath(__file__))
import csv
T={(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open(HERE+'/../../results/bipartite-girth8-rect/exact_table.csv'))}
T[15,21]=53
if os.environ.get('G8BOUNDS'):      # use only the cells of this csv as inputs; the header must be exactly m,n,ex_at_most
    T={}
    with open(os.environ['G8BOUNDS'],newline='') as f:
        rows=list(csv.reader(f))
    if not rows or rows[0]!=['m','n','ex_at_most']: raise SystemExit('G8BOUNDS: header must be exactly m,n,ex_at_most')
    for r in rows[1:]:
        if len(r)!=3: raise SystemExit('G8BOUNDS: bad row %r'%r)
        k=(int(r[0]),int(r[1]))
        if k in T or not 0<k[0]<=k[1]: raise SystemExit('G8BOUNDS: duplicate cell or m>n: %r'%r)
        T[k]=int(r[2])
U={}; CORE={}
def step(p,s):
    e=p
    while e+1-(e+1)//s<=p: e+=1
    return e
for s in range(1,75):
    for a in range(0,s//2+1):
        b=s-a
        if a==0: U[a,b]=0; continue
        if a<=2: U[a,b]=b if a==1 else b+1; continue
        pb=U[a,b-1] if b>a else U[b-1,a]
        d=min(step(pb,b),step(U[a-1,b],a)); g=T.get((a,b),d); U[a,b]=min(d,g)
        if g<d: CORE[a,b]=g
u=lambda a,b:U[min(a,b),max(a,b)]
def table(m,n,e): return [[e-u(m-a,n-b) for b in range(n)] for a in range(m)]
def core(m,n): return {k:v for k,v in CORE.items() if k!=(m,n) and ((k[0]<=m and k[1]<=n) or (k[1]<=m and k[0]<=n))}
