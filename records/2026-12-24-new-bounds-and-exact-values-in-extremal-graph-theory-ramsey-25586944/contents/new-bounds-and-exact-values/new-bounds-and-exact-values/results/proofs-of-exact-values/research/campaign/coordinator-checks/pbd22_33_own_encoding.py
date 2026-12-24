# own encoding of the 31 completions: T-half incidence x[p][B], 22 blocks from uncovered S pairs (2 T-points), 11 blocks (one per S point, 3 T-points)
import json,sys,subprocess,os,hashlib
from itertools import combinations as C
H=os.path.dirname(os.path.abspath(__file__)); BIN=H+'/../../f42-work/bin'
F=json.load(open(H+'/../zar-sweep/pbd2/configurations_11_3.json')); D=os.environ.get('TMP33','/tmp/pbd33'); os.makedirs(D,exist_ok=True)
def build(T,extra=True):
    cov={q for t in T for q in C(sorted(t),2)}; blocks=[(q,2) for q in C(range(11),2) if q not in cov]+[((s,),3) for s in range(11)]
    assert len(blocks)==33; X=lambda p,b:1+p*33+b; nv=11*33; cl=[]
    for b,(S,k) in enumerate(blocks):      # exactly k T-points, naive
        V=[X(p,b) for p in range(11)]
        cl+=[[-x for x in c] for c in C(V,k+1)]+[list(c) for c in C(V,12-k)]
    for s in range(11):                    # each S-T pair exactly once
        Bs=[b for b,(S,k) in enumerate(blocks) if s in S]; assert len(Bs)==5
        for p in range(11):
            cl.append([X(p,b) for b in Bs]); cl+=[[-X(p,b),-X(p,c)] for b,c in C(Bs,2)]
    for p,q in C(range(11),2):             # each T-T pair exactly once
        A=[]
        for b in range(33):
            nv+=1; A.append(nv); cl+=[[-nv,X(p,b)],[-nv,X(q,b)],[nv,-X(p,b),-X(q,b)]]
        cl.append(A); cl+=[[-a,-b] for a,b in C(A,2)]
    # implied: 2a+b=11 (S pairs) and a+2b=10 (T pairs) give a=4 SSTT and b=3 STTT blocks on each T-point; own sequential counter
    def exact(V,k):
        nonlocal nv
        prev=None                          # prev[i] <=> at least i+1 of the first j are true
        for j,x in enumerate(V):
            cur=[nv+1+i for i in range(k+1)]; nv+=k+1
            for i in range(k+1):
                a=prev[i] if prev else None; b=(prev[i-1] if prev else None) if i else True
                # cur_i <-> a or (x and b)
                if a: cl.append([-a,cur[i]])
                if b is True: cl.append([-x,cur[i]])
                elif b: cl.append([-x,-b,cur[i]])
                cl.append([-cur[i],x]+([a] if a else []))
                if b is None: cl.append([-cur[i]]+([a] if a else []))
                elif b is not True: cl.append([-cur[i],b]+([a] if a else []))
            prev=cur
        cl.append([prev[k-1]]); cl.append([-prev[k]])
    for p in range(11): exact([X(p,b) for b in range(22)],4); exact([X(p,b) for b in range(22,33)],3)
    if extra:                              # order of T: sort by the block used at S-point 0 then by membership (sound: fix T-points of S-point 0's blocks)
        i=0
        for b,(S,k) in enumerate(blocks):
            if 0 in S:
                r=next(r for r in range(1,11) if r not in S); Br=[c for c,(U,_) in enumerate(blocks) if r in U]; i0=i
                for _ in range(k): cl.append([X(i,b)]); i+=1
                # points i0..i-1 share block b, so they lie in different blocks at S-point r: order them there
                for p in range(i0,i-1):
                    cl+=[[-X(p,Br[u]),-X(p+1,Br[w])] for u in range(5) for w in range(u+1)]
        assert i==11
    return nv,cl
for j,T in enumerate(F):
    nv,cl=build(T); f=f'{D}/{j}.cnf'; open(f,'w').write(f'p cnf {nv} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    r=subprocess.run([BIN+'/cadical','-q','--lrat','--no-binary',f,f[:-3]+'lrat'],stdout=subprocess.PIPE,text=True); st=[l for l in r.stdout.split('\n') if l.startswith('s ')]
    v='-'
    if r.returncode==20:
        v=subprocess.run([BIN+'/cake_lpr',f,f[:-3]+'lrat'],stdout=subprocess.PIPE,text=True).stdout.strip()
    print(j,st,v,flush=True); os.remove(f); os.path.exists(f[:-3]+'lrat') and os.remove(f[:-3]+'lrat')
