"""splittest.py THEORYDIR SEED : case splits of split.py on SATISFIABLE root CNFs (e = ex of small cells), and forged case trees.
For a random model of the base CNF the matrix is fixed; every column taken as a branching column must leave a satisfiable case, down to a random full branch."""
import sys,random,types as _t,itertools
TD,seed=sys.argv[1],int(sys.argv[2]); sys.modules.setdefault('highspy',_t.SimpleNamespace(kHighsInf=float('inf'))); sys.path.insert(0,TD)
import local,chain,split
from pysat.solvers import Cadical153
rnd=random.Random(seed); U0=chain.bounds(chain.ledger(),None,20); st=dict(roots=0,sat=0,branches=0,overlap=0,lost=0,forged=0,accepted=0); trees=[]
def cl(spec): return [list(map(int,l.split()))[:-1] for l in local.encode(spec).decode().split('\n')[1:] if l]
def nx(spec):                      # variables of the free matrix entries: 2,3,... in reading order ('T' is variable 1)
    ln=spec.split('\n'); m=int(ln[0].split()[0]); return sum(l.count('?') for l in ln[1:1+m])
for m,n in ((11,12),(12,12),(12,13),(13,13),(12,14),(13,14),(14,14),(14,15),(15,15)):
    e=U0[m,n]
    try: c=local.Cell(m,n,e,U0)
    except local.TooBig: continue
    L=c.live(())
    if not L or len(L)>3000: continue
    st['cells']=st.get('cells',0)+1
    for i in rnd.sample(L,min(12,len(L))):
        sp=c.spec(i,L); cols=split.sections(sp)[2]; mult=[j for j in cols if cols[j]>1]; st['roots']+=1
        with Cadical153(bootstrap_with=cl(sp)) as s:
            if not s.solve(): continue
            mod=set(s.get_model())
        st['sat']+=1; N=nx(sp); fix=[v if v in mod else -v for v in range(2,2+N)]; ch=[]; rnd.shuffle(mult)
        for j in mult[:4]:
            ok=[]
            for z in range(cols[j]):
                with Cadical153(bootstrap_with=cl(split.case(sp,ch+[[j,z]]))) as s:
                    if s.solve(assumptions=fix): ok.append(z)
            st['branches']+=1; st['overlap']+=len(ok)>1
            if not ok: st['lost']+=1; print('LOST',m,n,i,j); break
            ch=ch+[[j,rnd.choice(ok)]]
        if len(mult)>=2: trees.append((cols,mult))
for cols,mult in trees[:60]:
    a,b=mult[:2]; full=[[[a,z]] for z in range(1,cols[a])]+[[[a,0],[b,w]] for w in range(cols[b])]; g=lambda T:split.covers([dict(choices=x) for x in T],cols); st['accepted']+=g(full)
    drop=rnd.choice(full)
    for bad in ([x for x in full if x is not drop],full+[full[0]],full[1:]+[[]],[[[a,0]]]+full[cols[a]:],[]): st['forged']+=1; assert not g(bad),bad
print(st,'trees',len(trees[:60]))
