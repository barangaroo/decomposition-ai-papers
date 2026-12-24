"""merge all witnesses (Borsik, plane sub-blocks, SAT) ; verify ; close under deletion/extension ; write lb2.json"""
import json,glob,sys
S='/tmp/claude-0/s/905588967860/scratchpad/'
N=int(sys.argv[1])
W={}
def tr(B,n): return [sum(1<<i for i in range(len(B)) if B[i]>>j&1) for j in range(n)]
def ok(B): return all((B[i]&B[j]).bit_count()<=1 for i in range(len(B)) for j in range(i))
def put(m,n,B,src):
    if m>n: B=tr(B,n); m,n=n,m
    if m<2 or n>N: return False
    e=sum(b.bit_count() for b in B)
    if e>W.get((m,n),(0,))[0]:
        assert len(B)==m and ok(B) and max(B)<1<<n; W[m,n]=(e,B,src); return True
for k,(e,B) in json.load(open(S+'lb.json')).items():
    m,n=map(int,k.split(',')); put(m,n,B,'borsik')
for f in glob.glob(S+'sub_out/*.txt')+glob.glob(S+'ls_out/*.txt'):
    for l in open(f):
        a=l.split()
        if len(a)<4 or len(a)!=3+int(a[0]): continue
        m,n=int(a[0]),int(a[1])
        put(m,n,[int(x[::-1],2) for x in a[3:]],f.split('/')[-1])
try:
    for l in open(S+'sat.jsonl'):
        k,c,r,s,R,t=json.loads(l)
        if s=='SAT': put(k[0],k[1],R,'sat')
except FileNotFoundError: pass
def ext(m,n,B):
    # add best new column greedily: choose rows set pairwise non-adjacent (independent set) greedy few tries
    adj=[0]*m
    import random
    A=[[ (B[i]&B[j])!=0 for j in range(m)] for i in range(m)]; best=[]
    for _ in range(30):
        p=list(range(m)); random.shuffle(p); s=[]
        p.sort(key=lambda i:sum(A[i])+random.random()*3)
        for i in p:
            if all(not A[i][j] for j in s): s.append(i)
        if len(s)>len(best): best=s
    return [b|(1<<n if i in best else 0) for i,b in enumerate(B)]
ch=True
from collections import deque
Q=deque(sorted(W))
while Q:
    m,n=Q.popleft(); e,B,src=W[m,n]; src=src.split('+')[0]+'+'
    d=[b.bit_count() for b in B]; T=tr(B,n); dc=[b.bit_count() for b in T]
    i=d.index(min(d)); j=dc.index(min(dc))
    c1=(m-1,n,B[:i]+B[i+1:]); c2=(n-1,m,T[:j]+T[j+1:])
    c3=(m,n+1,ext(m,n,B)); c4=(n,m+1,ext(n,m,T))
    for a,b,X in (c1,c2,c3,c4):
        if min(a,b)>=2 and put(a,b,X,src):
            k=(min(a,b),max(a,b))
            if k not in Q: Q.append(k)
json.dump({f'{m},{n}':[e,B,s] for (m,n),(e,B,s) in W.items()},open(S+'lb2.json','w'))
old={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb.json')).items()}
print('improved <=40:',[(k,old[k],W[k][0],W[k][2]) for k in sorted(old) if W[k][0]>old[k]])
