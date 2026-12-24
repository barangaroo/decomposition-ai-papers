import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
# independent re-derivation of ex(8,14)<=28 (girth>=8 bipartite), only star bound + deletion + 3-path count + distance-3 lemma
from math import comb
U={}
f3=lambda m:m*m//4
for (m,n) in [(5,8),(6,9),(6,10),(6,11),(7,12),(7,13),(7,14)]:
    U[(m,n)]=n+f3(m)
U[(6,8)]=U[(5,8)]*6//5; U[(7,8)]=U[(6,8)]*7//6
# (7,9): 3-path count, for every e >= 20 with min degree >= e-max(U(6,9),U(7,8)) >= 2
def bal(e,k): q,r=divmod(e,k); return r*(q+1)*q+(k-r)*q*(q-1)
m,n=7,9; ok=True
for e in range(20,m*n+1):
    dA=e-U[(6,9)]; dB=e-U[(7,8)]
    assert dA>=2 and dB>=2
    if not bal(e,m)+bal(e,n)-e > m*n-e: ok=False; print('fail',e)
U[(7,9)]=19 if ok else None
U[(7,10)]=U[(7,9)]*10//9; U[(8,9)]=U[(7,9)]*8//7; U[(8,10)]=min(U[(8,9)]*10//9,U[(7,10)]*8//7)
def lemma(m,n,Um1,Un1,claim):
    # assume e>=claim+1, A = m side
    e=claim+1; dA=e-Um1; dB=e-Un1
    assert dA>=1 and dB>=1
    dbmax=m//(1+(dA-1)*(dB-1))
    return dbmax*n < e, (dA,dB,dbmax,dbmax*n)
print('7,11',lemma(7,11,U[(6,11)],U[(7,10)],22)); U[(7,11)]=22
print('8,11',lemma(8,11,U[(7,11)],U[(8,10)],24)); U[(8,11)]=24
U[(8,12)]=min(U[(8,11)]*12//11,U[(7,12)]*8//7)
print('8,13',lemma(8,13,U[(7,13)],U[(8,12)],27)); U[(8,13)]=27
print('8,14',lemma(8,14,U[(7,14)],U[(8,13)],28))
print(sorted(U.items()))
