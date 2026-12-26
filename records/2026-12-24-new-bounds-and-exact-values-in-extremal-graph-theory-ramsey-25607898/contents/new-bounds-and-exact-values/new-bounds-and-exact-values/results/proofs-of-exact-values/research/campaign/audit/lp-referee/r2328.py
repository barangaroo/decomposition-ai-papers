"""r2328.py DIR : attack on g8-e/r23_28/enc.py.  (a) own orbit count; (b) every clause except the exact degrees against random girth-8 systems containing the ball, renumbered to a
symmetry-maximal form by own code; (c) mutants: the same test must notice deliberately wrong clauses."""
import sys,itertools,random,collections
sys.path.insert(0,sys.argv[1]); import enc
from pysat.solvers import Cadical153
# (a) invariant of a placement: for every group the two line counts, sorted; groups as a multiset.  H acts on each group as the full symmetry group of two pairs, and permutes the groups.
inv=set()
for s in range(4):
    for c in itertools.combinations(range(4,20),s):
        inv.add(tuple(sorted(tuple(sorted(sum((v-4)//2==2*g+l for v in c) for l in (0,1))) for g in range(4))))
key=lambda c:tuple(sorted(tuple(sorted(sum((v-4)//2==2*g+l for v in c) for l in (0,1))) for g in range(4)))
rep=enc.orbits(); print('(a) own count',len(inv),'theirs',len(rep),'one representative each:',{key(c) for c in rep}==inv and len(rep)==len(inv))
GEN=enc.generators(); ball=[(0,1,2,3)]+[(g,4+4*g+2*l,5+4*g+2*l) for g in range(4) for l in (0,1)]
okgen=all(p[p[i]]==i for p in GEN for i in range(23)) and all({frozenset(p[x] for x in L) for L in ball}=={frozenset(L) for L in ball} for p in GEN); print('generators are involutions that keep the ball:',okgen,len(GEN))
rnd=random.Random(11); base=enc.CardEnc.equals
class Free: clauses=[]; nv=0
def system():
    """greedy random size-3 lines on the non-root points: any two lines share <= 1 point, no triangle of lines"""
    L=[frozenset(x) for x in ball]; J={frozenset(p) for l in L for p in itertools.combinations(l,2)}; N=collections.defaultdict(set)
    for a,b in map(tuple,J): N[a].add(b); N[b].add(a)
    T=list(itertools.combinations(range(4,23),3)); rnd.shuffle(T); cnt=collections.Counter(); lim=rnd.choice((3,4))
    for t in T:
        if any(cnt[x]>=lim-(x<20) for x in t): continue
        if any(b in N[a] for a,b in itertools.combinations(t,2)): continue
        if any(N[a]&N[b] for a,b in itertools.combinations(t,2)): continue      # a common joined point would close a 6-cycle
        L.append(frozenset(t))
        for a,b in itertools.combinations(t,2): N[a].add(b); N[b].add(a)
        for x in t: cnt[x]+=1
    return L,N
def girth8(L):
    for a,b in itertools.combinations(L,2):
        if len(a&b)>1: return False
    return not any(a&b and b&c and a&c and not a&b&c for a,b,c in itertools.combinations(L,3))
def run(mut=None,rounds=40):
    bad=n=0; enc.CardEnc.equals=staticmethod(lambda **k:Free)
    for low in rep:
        k=3-len(low); deg={v:3 for v in range(4)}; deg.update({v:3 if v in low else 4 for v in range(4,20)}); deg.update({v:3 if i<k else 4 for i,v in enumerate((20,21,22))})
        G=[p for p in GEN if all(deg[v]==deg[p[v]] for v in range(23))]; top,cl=enc.build(low); 
        if mut: cl=mut(cl)
        S=Cadical153(bootstrap_with=cl); idx={p:i+1 for i,p in enumerate(itertools.combinations(range(23),2))}; order=list(idx)
        for _ in range(rounds):
            L,N=system(); assert girth8(L); P={p:int(p[1] in N[p[0]]) for p in order}
            while True:                                                            # climb to a numbering not improved by any allowed involution
                s=[P[p] for p in order]; b=None
                for p in G:
                    q={(i,j):P[tuple(sorted((p[i],p[j])))] for i,j in order}
                    if [q[x] for x in order]>s: b=q; break
                if b is None: break
                P=b
            n+=1; bad+=not S.solve(assumptions=[idx[p] if P[p] else -idx[p] for p in order])
        S.delete()
    enc.CardEnc.equals=base; return n,bad
r=run(); print('(b) random systems x placements',r[0],'rejected',r[1])
def drop_sign(cl): c=[x[:] for x in cl]; i=rnd.randrange(len(c)//2); c[i]=[-c[i][0]]+c[i][1:]; return c
def swaplex(cl): return [([x[0],-x[1]] if len(x)==2 and False else x) for x in cl]
det=0
for _ in range(12): det+=run(drop_sign,4)[1]>0
print('(c) one literal negated at random: noticed in',det,'of 12')
