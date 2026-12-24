"""rowtest.py DIR : real girth-8 graphs (repo witnesses, also with random edges removed) must satisfy every row of my LP, and each of their vertices must have a type on my list.  Then: damaged certificates."""
import sys,glob,re,os,random,json
Z=sys.argv[1]; sys.argv=['x',Z,'23','26','81']; exec(open('lpcheck2.py').read().split("\nif __name__=='__main__':")[0].replace('os.path.abspath(__file__)',"os.path.abspath('lpcheck2.py')"))
sys.path.insert(0,'..'); import acheck; rnd=random.Random(1); n_=bad=0; tight=Counter()
def test(B):
    global m,n,e,bad,n_
    m,n,e=len(B),len(B[0]),sum(map(sum,B)); U.cache_clear(); r=[sum(x) for x in B]; T=[list(z) for z in zip(*B)]; c=[sum(x) for x in T]
    if min(r)<1 or min(c)<1: return
    names,row,A,rhs=table(tuple(sorted(r)),tuple(sorted(c))); pos={q:i for i,q in enumerate(names)}; x=np.zeros(len(names),dtype=np.int64); n_+=1
    for side,(M,own,oth) in enumerate(((B,r,c),(T,c,r))):
        for i,v in enumerate(M):
            ty=tuple(sorted((oth[j],tuple(sorted(own[h] for h in range(len(M)) if h!=i and M[h][j]))) for j in range(len(v)) if v[j])); q=(('row','col')[side],own[i],fm(ty))
            if q not in pos: bad+=1; print('TYPE MISSING',m,n,e,q); return
            x[pos[q]]+=1
    z=A@x
    for k,i in row.items():
        ok=z[i]==rhs(k) if k[0] in('cnt','lab') else z[i]<=rhs(k)
        if not ok: bad+=1; print('ROW VIOLATED',m,n,e,k,z[i],rhs(k))
        elif k[0] in('two','three') and z[i]==rhs(k): tight[k[0]]+=1
for a,b in ((23,26),(23,32),(12,15),(15,17),(15,20),(18,20),(20,24),(21,26),(22,25)):
    f=glob.glob('../../../results/bipartite-girth8-rect/certs/b46_m%d_n%d_e*.g6'%(a,b))
    if not f: continue
    B=acheck.matrix(acheck.g6(open(f[0]).read()),a)
    for w in (0,1,2):
        C=[x[:] for x in B]
        for i,j in rnd.sample([(i,j) for i in range(a) for j in range(b) if B[i][j]],w): C[i][j]=0
        if max(max(map(sum,C)),max(map(sum,zip(*C))))<=6: test(C)
print('graphs',n_,'violations',bad,'inequalities met with equality',dict(tight))
m,n,e=23,26,81; U.cache_clear(); L=[l for l in open(Z+'/farkas_23_26_81.jsonl')]; led=defaultdict(set); res=Counter()
for q in csv.DictReader(open(Z+'/ad_23_26_81.csv')): led[int(q['pair'])].add((q['side'],int(q['D']),q['type']))
small=[l for l in L if len(json.loads(l).get('steps',[]))<12][:14]
for l in small:
    z=json.loads(l); k=max(range(len(z['y'])),key=lambda i:abs(z['y'][i][1])); z['y'][k][1]=-z['y'][k][1]
    k_,r,c,x,u,nt=job(json.dumps(z)); res['rejected' if x!='ok' or not set(u)<=led[k_] else 'accepted']+=1
print('largest multiplier with its sign changed:',dict(res))
