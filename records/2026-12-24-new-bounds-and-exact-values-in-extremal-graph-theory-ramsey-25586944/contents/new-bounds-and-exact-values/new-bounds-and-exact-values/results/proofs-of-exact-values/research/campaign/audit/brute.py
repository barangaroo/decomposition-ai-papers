"""Exhaustive ground truth, no SAT: ex_fam(m,n) by orderly row-by-row search with a plain girth test, for small m,n."""
import sys
from acheck import girth
def ex(m,n,g):
    best=0
    def ok(rows):
        A=[set() for _ in range(m+n)]
        for i,r in enumerate(rows):
            for j in range(n):
                if r>>j&1: A[i].add(m+j); A[m+j].add(i)
        return girth(A)>=g
    S=[sorted(range(1<<n),key=lambda r:-r)][0]
    def rec(rows,e,last):
        nonlocal best
        best=max(best,e)
        if len(rows)==m or e+(m-len(rows))*n<=best: return
        for r in S:
            if r>last: continue
            if r and all((r&q).bit_count()<2 for q in rows) and ok(rows+[r]): rec(rows+[r],e+r.bit_count(),r)
    rec([],0,1<<n); return best
if __name__=='__main__':
    from aenc import *; from bounds import Table; from drive import solve
    bad=0;cnt=0;CY=sys.argv[3]
    for fam,g in((sys.argv[1],int(sys.argv[2])),):
        for m in range(2,6):
            for n in range(2,7):
                e=ex(m,n,g)
                for sym in(True,False):
                    # vacuous table => only the plain definition is encoded
                    triv=lambda k,l:k*l
                    a=solve(encode(fam,m,n,e,triv,sym=sym,cyc=CY)[0],100)['status']; b=solve(encode(fam,m,n,e+1,triv,sym=sym,cyc=CY)[0],100)['status']
                    cnt+=1
                    if (a,b)!=('SAT','UNSAT'): bad+=1; print('MISMATCH',fam,m,n,e,sym,a,b)
                t=Table(fam)
                if t.U(m,n)<e: bad+=1; print('TABLE BOUND WRONG',fam,m,n)
        # tightest possible table: all bounds equal the true values, so every truncation/deletion clause is active
        ev={}
        for m in range(1,6):
            for n in range(1,8 if m<5 else 7): ev[m,n]=ev[n,m]=ex(m,n,g)
        for (m,n),e in ev.items():
            if m<2 or n<2: continue
            tab=lambda k,l:0 if 0 in(k,l) else ev[k,l]
            for sym in(True,False):
                a=solve(encode(fam,m,n,e,tab,sym=sym,cyc=CY)[0],100)['status']; b=solve(encode(fam,m,n,e+1,tab,sym=sym,cyc=CY)[0],100)['status']
                cnt+=1
                if (a,b)!=('SAT','UNSAT'): bad+=1; print('MISMATCH tight',fam,m,n,e,sym,a,b)
    print(sys.argv[1:],'tests',cnt,'bad',bad)
