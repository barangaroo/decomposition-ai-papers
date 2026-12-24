"""cyc.py SECS PROCS NMIN NMAX v:s,s,.. ... : PBD(v,{3,4}) with s quadruples and a cyclic automorphism group; all cycle types with <= 4 fixed points and <= 2 other lengths."""
import sys,os,subprocess,tempfile,time,json,itertools,math,random
from collections import Counter
from multiprocessing import Pool
W='/tmp/claude-0/s/367171328974/scratchpad/'; CAD='/home/user/decomposition.ai/research/f42-work/bin/cadical'; H=os.path.dirname(os.path.abspath(__file__))
def group(v,ct):
    p=list(range(v));b=0
    for c in ct:
        for k in range(c): p[b+k]=b+(k+1)%c
        b+=c
    G=[list(range(v))]
    while True:
        q=[p[i] for i in G[-1]]
        if q==G[0]: return G
        G.append(q)
def solve(v,s,P,tl,seed=0):
    t=(v*(v-1)//2-6*s)//3; assert 6*s+3*t==v*(v-1)//2; d=tempfile.mkdtemp(dir=W)
    try:
        with open(d+'/c','w') as f: e=subprocess.run([W+'km34',d+'/cols',str(t)],input='%d %d\n'%(v,len(P))+'\n'.join(' '.join(map(str,p)) for p in P),stdout=f,stderr=subprocess.PIPE,text=True).stderr.split()
        if int(e[2]): return 'EMPTY',e,None
        o=subprocess.run([CAD,'-q','-t',str(tl),'--seed=%d'%seed,d+'/c'],capture_output=True,text=True).stdout
        if 's SAT' not in o: return ('UNSAT' if 's UNSAT' in o else 'TO'),e,None
        M={int(x) for l in o.splitlines() if l[0]=='v' for x in l[1:].split()}; C=[tuple(map(int,l.split())) for l in open(d+'/cols')]
        B=sorted({tuple(sorted(p[i] for i in C[j-1])) for j in range(1,len(C)+1) if j in M for p in P})
        c=Counter(q for b in B for q in itertools.combinations(b,2)); assert len(c)==v*(v-1)//2 and set(c.values())=={1} and Counter(map(len,B))==Counter({4:s,3:t}); return 'SAT',e,B
    finally: subprocess.run(['rm','-rf',d])
def done(v,s): return os.path.exists(f'{H}/pbd_{v}_{s}.txt')
def job(a):
    v,s,ct,tl=a
    if done(v,s): return a,'have',0
    t=time.time(); r,e,B=solve(v,s,group(v,ct),tl)
    if B and not done(v,s): open(f'{H}/pbd_{v}_{s}.txt','w').write(' '.join('.'.join(map(str,b)) for b in B)+'\n')
    return a,r,round(time.time()-t,1)
def types(v,n):
    D=[d for d in range(2,n+1) if n%d==0]; out=[]
    for f in range(5):
        for A in D:
            for B in [0]+[d for d in D if d<A]:
                for y in (range(1,(v-f)//B+1) if B else [0]):
                    r=v-f-y*B
                    if r>0 and r%A==0 and math.lcm(A,B or 1)==n and r>=v//2: out.append((A,)*(r//A)+(B,)*y+(1,)*f)
    return out
if __name__=='__main__':
    tl,pr,a,b=map(int,sys.argv[1:5]); J=[]
    for x in sys.argv[5:]:
        v,ss=x.split(':'); v=int(v); J+=[(v,int(s),ct,tl) for n in range(a,b+1) for ct in types(v,n) for s in ss.split(',')]
    random.Random(1).shuffle(J); J.sort(key=lambda j:-math.lcm(*j[2])//4); print(len(J),'jobs',flush=True); cnt=Counter()
    with Pool(pr) as p:
        for (v,s,ct,_),r,t in p.imap_unordered(job,J):
            cnt[r]+=1
            if r in('SAT','TO'): print(v,s,dict(Counter(ct)),r,t,flush=True)
    print('END',cnt,flush=True)
