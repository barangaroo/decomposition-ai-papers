# structure B: r=(k,label) 9 points; M_x: 3 cross pairs on the six r's not labelled x, slots 0(d),1,2.
from itertools import product,combinations,permutations
R=[(k,l) for k in range(3) for l in range(3)]
def Ms(x):
    H=[[r for r in R if r[0]==k and r[1]!=x] for k in range(3)]
    out=[]
    for a,b,c in product((0,1),repeat=3): # which pt of group k goes to group k+1
        e=[]
        s=(a,b,c)
        for k in range(3): e.append(frozenset((H[k][s[k]],H[(k+1)%3][1-s[(k+1)%3]])))
        out.append(e)
    return out
arr=0;full=0;surv=0
trans=[tuple((k,l[k]) for k in range(3)) for l in product(range(3),repeat=3)]
for M0,M1,M2 in product(Ms(0),Ms(1),Ms(2)):
    E=[M0,M1,M2]; allE=[e for M in E for e in M]
    if len(set(allE))<9: continue
    arr+=1
    es=set(allE)
    T=[t for t in trans if not any(frozenset(p) in es for p in combinations(t,2))]
    sols=[]
    def go(j,ch,used):
        if len(ch)==6: sols.append(list(ch));return
        for i in range(j,len(T)):
            pr={frozenset(p) for p in combinations(T[i],2)}
            if not pr&used: go(i+1,ch+[T[i]],used|pr)
    go(0,[],set())
    for S in sols:
        full+=1
        # each f=1 point q: transversal + slots {0,0,1,2} partition R; slot-x quads: single (label x, with P_k) or edge of M_x
        ok=set()
        slot=[[frozenset([(k,x)]) for k in range(3)]+E[x] for x in range(3)]
        for t in S:
            rest=set(R)-set(t)
            for u,v in combinations(slot[0],2):
                for y in slot[1]:
                    for z in slot[2]:
                        if len(u)+len(v)+len(y)+len(z)==6 and u|v|y|z==rest: ok.add(t)
        if len(ok)>=4: surv+=1
        assert len(ok)<=1
print("M triples edge-disjoint",arr,"with 6 transversals",full,"with >=4 usable transversals",surv)
