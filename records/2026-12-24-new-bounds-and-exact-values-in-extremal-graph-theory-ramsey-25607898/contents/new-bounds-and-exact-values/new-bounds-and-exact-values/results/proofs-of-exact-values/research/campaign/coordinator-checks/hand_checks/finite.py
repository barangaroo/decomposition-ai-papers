from itertools import combinations, permutations, product
C2=lambda a:a*(a-1)//2
# --- K6
pm=[]
def pms(v):
    if not v: yield (); return
    for x in v[1:]:
        for r in pms([y for y in v[1:] if y!=x]): yield ((v[0],x),)+r
F=[frozenset(p) for p in pms(list(range(6)))]
facs=[c for c in combinations(F,5) if len(frozenset().union(*c))==15]
print("K6 matchings",len(F),"factorizations",len(facs),"pairwise common",{len(set(a)&set(b)) for a,b in combinations(facs,2)})
# --- octahedron: all 1-factorizations, iso to 4-cycle model
E8=[(a,b) for a,b in combinations(range(6),2) if b-a!=3]
O=[frozenset(m) for m in F if all(e in E8 for e in m)]
of=[c for c in combinations(O,4) if len(frozenset().union(*c))==12]
print("octahedron matchings",len(O),"1-factorizations",len(of))
auts=[p for p in permutations(range(6)) if all((p[a]-p[a+3])%6==3 for a in range(3))]
im=lambda f,p:frozenset(frozenset(tuple(sorted((p[a],p[b]))) for a,b in m) for m in f)
print("orbit of first:",len({im(of[0],p) for p in auts}),"automorphisms",len(auts))
# directed 4-cycles
arcs=[(k,t) for k in range(4) for t in range(4) if k!=t]
W=[]
for p in permutations(range(4)):
    x=0;o=[]
    for _ in range(4): o.append(x);x=p[x]
    if len(set(o))==4: W.append(frozenset((k,p[k]) for k in range(4)))
print("words",len(W),"per arc",{sum(a in w for w in W) for a in arcs},"meets",sorted(sorted(len(w&v) for v in W if v!=w) for w in W)[0])
cross=[frozenset(c) for c in combinations(arcs,2) if c[0][0]!=c[1][0] and not any(set(c)<=w for w in W)]
dig=[c for c in cross if len({x for a in c for x in a})==2]
ch=[c for c in cross if len({a[1] for a in c})==1]
print("left pairs",len(cross),"digons",len(dig),"cherries",len(ch))
typ=lambda c:frozenset(a[0] for a in c)
# --- end game for n=4, full search without 'forced cover' lemma:
# z covers all 12 arcs by r words + pair blocks; exactly one block or quad for each P: types distinct, P missing two form the quads used
B=[("w",i,w) for i,w in enumerate(W)]+[("p",i,c) for i,c in enumerate(cross)]
covers=[]
def rec(left,ch_):
    if not left: covers.append(ch_);return
    a=min(left)
    for j,b in enumerate(B):
        if a in b[2] and b[2]<=left: rec(left-b[2],ch_+(j,))
rec(frozenset(arcs),())
quads=[frozenset(map(frozenset,q)) for q in (((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2)))]
good=[]
for c in covers:
    ty=[typ(B[j][2]) for j in c if B[j][0]=="p"]; r=sum(B[j][0]=="w" for j in c)
    if len(set(ty))<len(ty): continue
    miss=set(map(frozenset,combinations(range(4),2)))-set(ty)
    # P_ij met on a pair block of type complement(ij); quads used cover complement set
    q=[i for i,Q in enumerate(quads) if Q<=miss]
    if sum(len(quads[i]) for i in q)!=len(miss): continue
    assert len(q)==r
    good.append((r,frozenset(c),tuple(q)))
from collections import Counter
print("covers",len(covers),"admissible by r",Counter(g[0] for g in good))
print("digons used when r>=1:",{sum(1 for j in g[1] if B[j][0]=="p" and B[j][2] in dig) for g in good if g[0]>=1})
# choose 3 a's (r=1, quads 0,1,2; pairwise share no 5-block) and 5 v's; word cap 1, pair cap 2, quad cap: 1 v each
cap=[1 if b[0]=="w" else 2 for b in B]
A=[[g for g in good if g[0]==1 and g[2]==(i,)] for i in range(3)]
cnt=0;nodes=0;best=0
def go(k,start,use,qs,chosen):
    global cnt,nodes,best
    nodes+=1;best=max(best,k)
    if k==5:
        if all(use[j]==cap[j] for j in range(len(B))) and len(qs)==3: cnt+=1
        return
    for i in range(start,len(good)):
        g=good[i]
        if any(use[j]>=cap[j] for j in g[1]) or set(g[2])&qs: continue
        if any(len(g[1]&h[1])>1 for h in chosen): continue
        # a_i and v share quad i => no further common block
        if any((len(g[1]&h[1])+len(set(g[2])&set(h[2])))>1 for h in chosen): continue
        u=list(use)
        for j in g[1]:u[j]+=1
        go(k+1,i,u,qs|set(g[2]),chosen+[g])
nA=0
for a in product(*A):
    use=[0]*len(B)
    for g in a:
        for j in g[1]:use[j]+=1
    if any(use[j]>cap[j] for j in range(len(B))) or any(x[1]&y[1] for x,y in combinations(a,2)): continue
    nA+=1; go(0,0,use,set(),list(a))
print("A-choices",nA,"complete endgames",cnt,"nodes",nodes,"max v's placed",best)
