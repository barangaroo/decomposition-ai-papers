"""Theorems 3 and 4 on finite ranges: every connected subset (interval) of each path frame, all sizes, exact counts."""
import check  # refuses python -O
from itertools import product
def packs(W):
    """class -> max number of disjoint intervals (greedy is exact for equal-length intervals)."""
    N=len(W)+2; out={'.':N,'':N//2}
    for m in range(1,len(W)+1):
        last={}; cnt={}
        for i in range(len(W)-m+1):
            y=W[i:i+m]; y=min(y,y[::-1])
            if i>=last.get(y,0): cnt[y]=cnt.get(y,0)+1; last[y]=i+m+2
        out.update(cnt)
    return out
def identifies(W,X,t):
    c=packs(W); X=min(X,X[::-1])
    return [y for y,v in c.items() if v==t]==[X]
def need(ok,*why):
    if not ok: raise SystemExit(('FAIL',)+why)
n1=n2=0
for k in range(3,13):
    for t in range(2,19):
        M=(k-1)*t if t<=k-1 else k*(t-1)+1
        W='0'*(k-2)+'1'+'0'*(M-2)
        need(len(W)+2==max(k*t,(k-1)*(t+1)),'area',k,t)
        need(identifies(W,'0'*(k-2),t),'bar',k,t)
        S=W.translate(str.maketrans('01','10')); need(identifies(S,'1'*(k-2),t),'stair',k,t); n1+=2
        need(not identifies(W[:-1],'0'*(k-2),t),'control: one cell fewer must fail',k,t)
mut=0
for k in range(3,19):
    n=k-2
    for h in product('01',repeat=(n+1)//2):
        h=''.join(h); X=h+h[::-1][n%2:]; b='1' if X[0]=='0' else '0'
        need(len(X)==n and X==X[::-1],'pal'); W=X+b+X+X
        need(len(W)+2==3*(k-1) and identifies(W,X,2),'palindrome',X); n2+=1
        mut+=identifies(X+X[0]+X+X,X,2)
print(f"PATHS OK: {n1} bar and staircase cases (k=3..12, t=2..18), {n2} palindromes (k=3..18), wrong middle letter rejected {n2-mut} times")
