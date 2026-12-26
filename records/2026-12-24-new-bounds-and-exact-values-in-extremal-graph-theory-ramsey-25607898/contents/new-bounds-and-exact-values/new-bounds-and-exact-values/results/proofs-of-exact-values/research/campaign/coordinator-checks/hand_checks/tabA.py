from itertools import product,combinations
def options(P,own):
    R=[(i,x) for i in range(6) if i not in own for x in P[i]]
    res=[]
    for f in combinations(R,2):
        if f[0][1]==f[1][1] or f[0][0]==f[1][0]: continue
        rest=[r for r in R if r not in f]
        H=[[r for r in rest if r[1]==x] for x in 'abc']
        if any(len(h)!=2 for h in H): continue
        for b,c in product((0,1),repeat=2):
            T=(H[0][0],H[1][b],H[2][c]); U=(H[0][1],H[1][1-b],H[2][1-c])
            if all(len({r[0] for r in t})==3 for t in (T,U)): res.append((f,T,U))
    return res
miss={'a':'bc','b':'ac','c':'ab'}
def prs(o): return [frozenset(p) for t in o for p in combinations(t,2)]
pats=[p for p in product('abc',repeat=6) if all(p[i]!=p[(i+1)%6] for i in range(6)) and all(p.count(x)==2 for x in 'abc')]
print("proper colourings",len(pats))
from collections import Counter
print("max antipodal types",Counter(sum(p[i]==p[i+3] for i in range(3)) for p in pats))
res=Counter()
for p in pats:
    P=[miss[x] for x in p]
    opts=[options(P,(i,(i+1)%6)) for i in range(6)]
    assert all(len(o)==8 for o in opts)
    for i in range(6):
        for o in opts[i]:
            assert len({frozenset(r[0] for r in e) for e in prs(o)})==6
    st=[0,0,0]
    def go(i,used,fp):
        st[2]=max(st[2],i)
        if i==6: st[1]+=1;return
        for o in opts[i]:
            pr=set(prs(o))
            if used&pr or fp&set(o[0]): continue
            st[0]+=1; go(i+1,used|pr,fp|set(o[0]))
    go(0,set(),set()); res[(sum(p[i]==p[i+3] for i in range(3)),)+tuple(st)]+=1
print("(antipodal,nodes,solutions,max depth):",dict(res))
P=['bc','ac','ab','bc','ac','ab']; N={2:'X',3:'V',4:'W',5:'Y'}
for o in options(P,(0,1)):
    c=lambda A,B:sum({N[r[0]] for r in e}=={A,B} for e in prs(o))
    print(' | '.join(' '.join(r[1]+N[r[0]] for r in t) for t in o)," XW",c('X','W'),"VY",c('V','Y'),"XY",c('X','Y'))
