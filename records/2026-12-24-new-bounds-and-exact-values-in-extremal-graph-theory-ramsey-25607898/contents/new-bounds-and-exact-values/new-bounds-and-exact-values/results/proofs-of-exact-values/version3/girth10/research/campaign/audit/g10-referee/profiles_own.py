# own enumeration of column profiles by multi-vertex deletion (P1), and the ball inequality (P2) with an own lower bound for the sum of squares
import sys,itertools
sys.argv=[sys.argv[0]]+sys.argv[1:]; P=sys.argv[1]; sys.path.insert(0,P); import plan as PL
def own(m,n,E):
    U=lambda a,b:0 if min(a,b)<=0 else PL.U[PL.key(a,b)]
    need=[0]+[E-U(m,n-k) for k in range(1,n)]; cm=max(0,need[1]); rm=max(0,E-U(m-1,n)); out=set()
    def rec(seq,s):
        j=len(seq)
        if j==n:
            if s==E: out.add(tuple(seq))
            return
        d=seq[-1] if seq else cm
        while s+d*(n-j)<=E and d<=m:
            if j+1>=n or s+d>=need[j+1]: rec(seq+[d],s+d)
            d+=1
    rec([],0); keep=set()
    for a in out:
        W=sum(x*(x-1) for x in a); Q=sum(x*(x-1)**2 for x in a)
        # lower bounds for w: every row >= rm*(cm-1); at least sum of the j largest minus j(j-1)/2 rows have w >= a_j-1+(rm-1)(cm-1)
        lo=[rm*(cm-1)]*m; b=sorted(a,reverse=True)
        for j in range(1,8):
            c=min(m,sum(b[:j])-j*(j-1)//2); v=b[j-1]-1+(rm-1)*(cm-1)
            for i in range(c): lo[i]=max(lo[i],v)
        r=W-sum(lo)
        if r<0: continue
        w=sorted(lo)
        for _ in range(r): w[0]+=1; w.sort()
        if m+W+sum(x*x for x in w)-Q<=m*m: keep.add(a)
    return len(out),keep
for m,n in ((24,28),(25,25),(23,29),(27,31),(26,29),(29,30),(24,32)):
    E=PL.TABLE[m,n][0]+1
    for M,N in {(m,n),(n,m)}:
        try: k,mine=own(M,N,E)
        except RecursionError: continue
        th={tuple(sorted(a)) for a,_,_ in PL.surviving(M,N,E)[2]}; print((M,N),'E',E,'after deletion',k,'mine',len(mine),'theirs',len(th),'equal',mine==th,'mine not in theirs',len(mine-th),flush=True)
