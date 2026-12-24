"""Lower bounds: decode the sparse6 witnesses with own code, check simple, bipartite, number of edges, girth >= 10; write them as edge lists with sides."""
import os
from collections import deque
H=os.path.dirname(os.path.abspath(__file__))
def s6(t):
    t=t.strip();assert t[0]==':';b=[ord(c)-63 for c in t[1:]];
    if b[0]==63: assert b[1]<63;n=(b[1]<<12)+(b[2]<<6)+b[3];b=b[3:]      # order >= 63: '~' and 18 bits
    else: n=b[0]
    k=max(1,(n-1).bit_length());z=''.join(f'{x:06b}' for x in b[1:]);v=i=0;E=set()
    while i+1+k<=len(z):
        if z[i]=='1': v+=1
        x=int(z[i+1:i+1+k],2);i+=1+k
        if v>=n or x>=n: break
        if x>v: v=x
        else: assert x!=v and (x,v) not in E,'loop or double edge';E.add((x,v))
    return n,E
for f,N,M in(('witness_63_90',63,90),('witness_64_92',64,92)):
    n,E=s6(open(f'{H}/{f}.s6').read());assert (n,len(E))==(N,M);A=[[] for _ in range(n)]
    for a,b in E: A[a].append(b);A[b].append(a)
    col=[None]*n;girth=99
    for r in range(n):
        if col[r] is None:
            col[r]=0;q=deque([r])
            while q:
                x=q.popleft()
                for y in A[x]:
                    if col[y] is None: col[y]=1-col[x];q.append(y)
                    else: assert col[y]!=col[x],'odd cycle'
        d={r:0};p={r:-1};q=deque([r])
        while q:
            x=q.popleft()
            for y in A[x]:
                if y not in d: d[y]=d[x]+1;p[y]=x;q.append(y)
                elif p[x]!=y: girth=min(girth,d[x]+d[y]+1)
    assert girth>=10;S=[[v for v in range(n) if col[v]==c] for c in(0,1)]
    with open(f'{H}/{f}.txt','w') as g: g.write(f'# {N} vertices, {M} edges, bipartite, girth {girth}, sides {len(S[0])} {len(S[1])} (of one 2-colouring)\n# Source: N. Afzaly and B. McKay, https://users.cecs.anu.edu.au/~bdm/data/extremal.html (first graph of the file for this order)\n'+'\n'.join(f'{a} {b}' for a,b in sorted(E))+'\n')
    print(f,'vertices',n,'edges',len(E),'girth',girth,'sides',len(S[0]),len(S[1]),'OK')
