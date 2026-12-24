import sys,glob,re; sys.argv=['x','24','26','130']
from gen_enum import *
from multiprocessing import Pool
def dec(s):
    b=[ord(c)-63 for c in s]
    if b[0]==63: n=(b[1]<<12)|(b[2]<<6)|b[3]; b=b[3:]
    else: n=b[0]
    bits=[(x>>(5-i))&1 for x in b[1:] for i in range(6)]; adj=[set() for _ in range(n)]; k=0
    for j in range(n):
        for i in range(j):
            if bits[k]: adj[i].add(j);adj[j].add(i)
            k+=1
    return adj
def job(f):
    m,n,e=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups())
    a=dec(open(f).read().split()[0].replace('>>graph6<<',''))
    col={}
    for s in range(len(a)):
        if s in col: continue
        col[s]=0; st=[s]
        while st:
            u=st.pop()
            for v in a[u]:
                if v not in col: col[v]=1-col[u]; st.append(v)
                assert col[v]!=col[u]
    A=[v for v in col if col[v]==0];B=[v for v in col if col[v]]
    if len(a)<m+n or {len(A),len(B)}!={m,n}: return f,'skip',len(A),len(B)
    assert sum(map(len,a))==2*e and all(len(a[u]&a[v])<=1 for X in(A,B) for u in X for v in X if u<v)
    r=[]
    for X,Y in((A,B),(B,A)):
        sq={}
        for v in X: sq[len(a[v])]=sq.get(len(a[v]),0)+1
        r.append(feas(sq,len(Y),len(Y)-1)[0])
        if m in(23,24) and (m,n)in((23,25),(24,26)): r.append((len(X),sq))
    return f.split('/')[-1],r
if __name__=='__main__':
    F=glob.glob('../../results/zarankiewicz-rect/certs/*.g6')
    with Pool(4) as p: R=p.map(job,F)
    print(len(R)); 
    for r in R:
        if r[1]=='skip' or 'INFEASIBLE' in r[1] or 'n25_e121' in r[0] or 'n26_e129' in r[0]: print(r)
    print(sum(1 for r in R if r[1]!='skip' and 'INFEASIBLE' not in r[1]),'ok')
