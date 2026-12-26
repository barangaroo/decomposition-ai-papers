#!/usr/bin/env python3
"""Direct test of Lemmas 2 and 3 on real girth>=10 graphs (all certs in both orientations, plus random greedy graphs with columns up to
size 9), and exact check of the two lower-bound witnesses."""
import glob,re,os,random,math
import recount as R, controls as Q, networkx as nx
U=R.UB({})
def test(A,rows,cols,E):
    m,n=len(rows),len(cols); p={v:sum(len(A[j])-1 for j in A[v]) for v in rows}; sq={v:sum((len(A[j])-1)**2 for j in A[v]) for v in rows}; tot=0;l2=0
    for v in rows:
        N={u for j in A[v] for u in A[j]}-{v}; assert len(N)==p[v]
        N2={w for u in N for j in A[u] for w in A[j]}|{v}
        lhs=1+sum(1+p[u] for u in N)-sq[v]; assert lhs==len(N2)<=m; tot+=lhs   # the ball count is exact
        c=sorted(len(A[j]) for j in A[v])
        for t in range(len(c)+1):
            u=U(m-1,n-t) if n-t>0 and m>1 else None
            if u is not None: l2+=1; assert len(c)+sum(c[:t])>=E+t-u
    assert tot==sum(1+p[v]+p[v]**2-sq[v] for v in rows)<=m*m
    return l2
n=l2=0
for f in sorted(glob.glob(os.path.join(R.L,"certs","*.g6"))):
    a,b,e=map(int,re.search(r"m(\d+)_n(\d+)_e(\d+)",f).groups()); N,ed=Q.g6(f); assert len(ed)==e and Q.girth(N,ed)>=10; A,s=Q.sides(N,ed,a); o=[z for z in range(N) if z not in s]
    for r,c in ((s,o),(o,s)): l2+=test(A,r,c,e); n+=1
    if (a,b,e) in ((18,23,53),(19,24,56)):
        G=nx.from_graph6_bytes(open(f,"rb").read().split()[0]); S=set(s)
        assert set(map(frozenset,G.edges))==set(map(frozenset,ed)) and all((u in S)!=(v in S) for u,v in ed)
        print("WITNESS",os.path.basename(f),"sides",len(s),len(o),"edges",len(set(map(frozenset,ed))),"girth own",Q.girth(N,ed),"networkx",nx.girth(G),"components",nx.number_connected_components(G))
print("cert orientations",n,"Lemma 2 instances",l2,"ok")
rnd=random.Random(5); k=0; mx=0
for _ in range(3000):
    m,nc=rnd.randint(6,24),rnd.randint(3,20); A=[[] for _ in range(m+nc)]; ed=[]
    w=[rnd.random()**3 for _ in range(nc)]
    for _ in range(rnd.randint(20,200)):
        a,j=rnd.randrange(m),m+rnd.choices(range(nc),w)[0]
        if j in A[a]: continue
        D={a:0};q=[a]
        for z in q:
            for y in A[z]:
                if y not in D: D[y]=D[z]+1;q.append(y)
        if D.get(j,99)>=9: A[a].append(j);A[j].append(a);ed.append((a,j))
    cols=[j for j in range(m,m+nc) if A[j]]; mx=max(mx,max(map(lambda j:len(A[j]),cols)))
    p={v:sum(len(A[j])-1 for j in A[v]) for v in range(m)}
    for v in range(m):
        N={u for j in A[v] for u in A[j]}-{v}; N2={x for u in N for j in A[u] for x in A[j]}|{v}
        assert 1+sum(1+p[u] for u in N)-sum((len(A[j])-1)**2 for j in A[v])==len(N2); k+=1
print("random graphs 3000, Lemma 3 local instances",k,"largest column",mx,"ok")
