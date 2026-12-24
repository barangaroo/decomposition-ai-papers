"""Own sweep: does any claimed value follow without search?  Best of: star bound (Mantel / A006856), the published totals E(N) (max over m+n=N
of the Afzaly-McKay read-off values), Hoory's Moore-type inequality, and repeated min-degree deletion on either side."""
import csv
from functools import lru_cache
from cells import *
F4=[0,0,1,2,3,5,6,8,10,12,15,16,18,21,24,26,28,31,34,38,41,44,47,50,54,57,61,65,68,72,76,80,85]
def hoory(m,n,g):
    # average-degree Moore bound (Hoory 2002): with dl=e/m, dr=e/n, girth 2k: m>=1+..., both sides; largest e satisfying it
    best=0
    for e in range(1,m*n+1):
        a,b=e/m-1,e/n-1           # branching at an m-vertex / n-vertex
        if a<0 or b<0: best=e; continue
        k=g//2
        def ball(first,second):   # sum_{i<k} of tree levels on the side counted
            tot=0; 
            for i in range(k): tot+=first**((i+1)//2)*second**(i//2)
            return tot
        if n>=ball(a,b)-1e-9 and m>=ball(b,a)-1e-9: best=e
        else: break
    return best
hits=[]
for fam,C,d,g in(('g8',G8,'bipartite-girth8-rect',8),('g10',G10,'bipartite-girth10-rect',10)):
    tab={(int(r['m']),int(r['n'])):(int(r['ex']),r['new']) for r in csv.DictReader(open(f'{R}/{d}/exact_table.csv'))}
    EN={}
    for (m,n),(e,_) in tab.items(): EN[m+n]=max(EN.get(m+n,0),e)
    f=(lambda m:m*m//4) if g==8 else (lambda m:F4[m] if m<len(F4) else 10**9)
    @lru_cache(None)
    def U(m,n):
        if m>n: m,n=n,m
        if m<=1: return n*m
        return min(n+f(m),m+f(n),EN.get(m+n,10**9),hoory(m,n,g),m*U(m-1,n)//(m-1),n*U(m,n-1)//(n-1))
    for (m,n),e in sorted(C.items(),key=lambda x:sum(x[0])):
        u=U(m,n); print(fam,(m,n),'ex',e,'best elementary',u,'star',min(n+f(m),m+f(n)),'E(N)',EN.get(m+n),'hoory',hoory(m,n,g),'<== ELEMENTARY' if u<=e else '')
