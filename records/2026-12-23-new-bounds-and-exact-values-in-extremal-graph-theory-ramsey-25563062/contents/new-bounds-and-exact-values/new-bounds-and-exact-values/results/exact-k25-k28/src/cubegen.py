# general cube generator for cases (i) delta=7, (ii) delta=8, (iii) delta=9 within Delta=10.
import sys, subprocess, networkx as nx
from pysat.card import CardEnc, EncType
import gen3, gen4
USE4=set()
GENG='/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/nauty/geng'
n=22
def case_params(c):
    if c=='i':   return dict(D=7, degrange=(7,10), geng=['-D2','7'], filt=lambda d: True)
    if c=='ii':  return dict(D=8, degrange=(8,10), geng=['-D3','8'], filt=lambda d: sum(1 for x in d if x==0)<=4)
    if c=='iii': return dict(D=10,degrange=(9,10), geng=['-D4','10','18:20'], filt=lambda d: sum(4-x for x in d)<=4)
    if c=='ii1': return dict(D=9,degrange=(8,10), geng=['-D3','9','12:13'], filt=lambda d: True)
    if c=='ii2': return dict(D=8, degrange=(8,10), geng=['-D3','8'], filt=lambda d: sum(1 for x in d if x==0)<=4)
    if c=='91': return dict(D=9,degrange=(8,9), geng=['-D3','9','12:13'], filt=lambda d: True)
    if c=='92': return dict(D=9,degrange=(8,9), geng=['-D3','9'], filt=lambda d: sum(max(0,2-x) for x in d)<=3)
    if c=='iia': return dict(D=8, degrange=(8,10), geng=['-D2','8'], filt=lambda d: True)
    if c=='iib': return dict(D=8, degrange=(8,10), geng=['-D3','8'], filt=lambda d: sum(1 for x in d if x==0)<=4)
    if c=='98': return dict(D=8,degrange=(8,9), geng=['-D2','8'], filt=lambda d: True)
    if c=='9': return dict(D=9,degrange=(8,9), geng=['-D3','9'], filt=lambda d: sum(max(0,2-x) for x in d)<=3)
    if c=='iii1': return dict(D=9,degrange=(9,10), geng=['-D3','9','12:13'], filt=lambda d: True)
    if c=='iiiA': return dict(D=10,degrange=(9,10), geng=['-D4','10','19:20'], filt=lambda d: sum(4-x for x in d)<=2)
def base(c):
    P=case_params(c); D=P['D']
    if c in USE4: e=gen4.build(n,D,P['degrange'],lexN=False,D_is_max=(c in ('iii','iiiA','9','91','92')))
    else: e=gen3.build(n,D,degrange=P['degrange'],lexN=False,D_is_max=(c in ('iii','iiiA','9','91','92')))
    N=list(range(1,D+1)); M=list(range(D+1,n))
    lo,hi=P['degrange']
    # Delta = 10 exactly: some vertex has degree >= 10 (sound: these cases are inside Delta=10)
    if c not in ('9','91','92','98'): e.cls.append([e.ge(v,10) for v in range(n)])
    if c=='i':
        for y in M:   # G_B[M] 6-regular (Lemma J)
            L=[-e.x(y,w) for w in M if w!=y]; e.atleast(L,6); e.atmost(L,6)
        for x in N:
            L=[-e.x(x,w) for w in M]; e.atleast(L,7); e.atmost(L,8)
        e.cls+=CardEnc.atmost([-e.x(x,w) for x in N for w in M],50,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='iii':
        # sum_y (4-beta_N(y)) <= 4 (Lemma K)
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],40,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='ii1':
        # case ii (delta=8, Delta=10), split (ii-1): vertex 0 has degree 9 and only degree-9 neighbours.
        # pen(0)=0 (9+d-19<=0 for d<=10; 17-9-d<=0 for d>=8), cap(x,0)=3, cap(y,0)=min(4,d_y-4)=4 -> Lemma M.
        e.cls.append([-e.ge(v,9) for v in range(n)])          # some vertex of degree 8 (delta = 8)
        for x in N: e.cls.append([e.ge(x,9)]); e.cls.append([-e.ge(x,10)])
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],45,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='ii2':
        # case ii, split (ii-2): every degree-9 vertex has a blue neighbour of degree 8 or 10
        for v in range(n):
            cl=[-e.ge(v,9), e.ge(v,10)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('ii2',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,-e.ge(u,9),e.ge(u,10)])
            e.cls.append(cl)
    if c=='91':
        # Delta=9, split (9-1): vertex 0 of degree 9 has only degree-9 neighbours (Lemma M analogue)
        for x in N: e.cls.append([e.ge(x,9)])
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],45,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='92':
        # Delta=9, split (9-2): every degree-9 vertex has a degree-8 blue neighbour
        for v in range(n):
            cl=[-e.ge(v,9)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('92',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,-e.ge(u,9)])
            e.cls.append(cl)
    if c=='iia':
        # case ii, split (ii-alpha): vertex 0 := a degree-8 vertex with no degree-10 blue neighbour; lambda_x <= d_x-7 <= 2
        for x in N: e.cls.append([-e.ge(x,10)])
    if c=='iib':
        # case ii, split (ii-beta) AND (ii-2): every degree-8 vertex has a degree-10 blue neighbour, and
        # every degree-9 vertex has a blue neighbour of degree 8 or 10. Vertex 0 := any degree-8 vertex (Lemma L).
        for v in range(n):
            cl=[e.ge(v,9)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('iib',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,e.ge(u,10)])
            e.cls.append(cl)
        for v in range(n):
            cl=[-e.ge(v,9), e.ge(v,10)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('ii2',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,-e.ge(u,9),e.ge(u,10)])
            e.cls.append(cl)
    if c=='98':
        # Delta=9, split (9-2) re-covered with vertex 0 := a degree-8 vertex (exists in (9-2)); lambda_x <= d_x-7 <= 2.
        for v in range(n):
            cl=[-e.ge(v,9)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('92',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,-e.ge(u,9)])
            e.cls.append(cl)
    if c in ('9','92'):
        # Lemma G: every y in M has >=1 blue nbr in N, total >= 45
        for y in M: e.atleast([-e.x(y,x) for x in N],1)
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],45,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='iii1':
        # case iii-1: vertex 0 has degree 9 and no degree-10 neighbour (Lemma M); sum_y beta_N(y) >= 45
        for x in N: e.cls.append([-e.ge(x,10)])
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],45,vpool=e.pool,encoding=EncType.totalizer).clauses
    if c=='iiiA':
        # vertex 0 has a degree-10 neighbour (case split), so sigma(0)<=3: sum_y beta_N(y) >= 41 (Lemma K)
        e.cls.append([e.ge(x,10) for x in N])
        # restrict to case iii-2 (case iii-1 is handled by its own cubes): every degree-9 vertex has a degree-10 blue nbr
        for v in range(n):
            cl=[e.ge(v,10)]
            for u in range(n):
                if u==v: continue
                a=e.pool.id(('iii2',v,u)); cl.append(a)
                e.cls.append([-a,-e.x(v,u)]); e.cls.append([-a,e.ge(u,10)])
            e.cls.append(cl)
        e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],41,vpool=e.pool,encoding=EncType.totalizer).clauses
    return e,D
if __name__=='__main__':
    c=sys.argv[1]; outdir=sys.argv[2]
    P=case_params(c)
    gs=subprocess.run([GENG,'-q']+P['geng'],capture_output=True,text=True).stdout.split()
    keep=[(s,G) for s in gs for G in [nx.from_graph6_bytes(s.encode())] if P['filt']([d for _,d in G.degree()])]
    open('%s/H_%s.g6'%(outdir,c),'w').write('\n'.join(s for s,_ in keep)+'\n')
    e,D=base(c); body='\n'.join(' '.join(map(str,cl))+' 0' for cl in e.cls)+'\n'
    lim=int(sys.argv[3]) if len(sys.argv)>3 else len(keep)
    for k,(s,G) in enumerate(keep[:lim]):
        Es={(min(a,b),max(a,b)) for a,b in G.edges()}
        units=[(-e.x(i+1,j+1) if (i,j) in Es else e.x(i+1,j+1)) for i in range(D) for j in range(i+1,D)]
        with open('%s/c%s_%04d.cnf'%(outdir,c,k),'w') as f:
            f.write('c cube case %s H=%s\np cnf %d %d\n'%(c,s,e.pool.top,len(e.cls)+len(units)))
            f.write(body); f.write(''.join('%d 0\n'%u for u in units))
    print('case',c,'cubes',len(keep),'written',min(lim,len(keep)))
