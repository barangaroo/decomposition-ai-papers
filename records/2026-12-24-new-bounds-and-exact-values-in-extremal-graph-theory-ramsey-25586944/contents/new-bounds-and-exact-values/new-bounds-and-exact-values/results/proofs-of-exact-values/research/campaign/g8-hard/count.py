"""Planning: number of degree pairs passing the prefix deletion test, and of those left by the filter.  Usage: count.py m n e jobs [maxpairs]"""
import sys
from multiprocessing import Pool
from collections import Counter
import bounds, filter_pairs as F, nbhd_lp as L, star_lp as S1
def go(a): V,K,h,A=S1.model(*a); return L.farkas(V,K,h,A,set()) is not None
m,n,e,j=map(int,sys.argv[1:5]); q=F.mk(m,n,e); Cs=F.seqs(m,n,e); Rs=F.seqs(n,m,e)
print(m,n,e,'U-values: del col',bounds.u(m,n-1),'del row',bounds.u(m-1,n),'| col seqs',len(Cs),'row seqs',len(Rs),flush=True)
if len(Cs)*len(Rs)>10**6: sys.exit('too many sequence pairs, stopping')
P=[(r,c,m,n,e) for c in Cs for r in Rs if F.pairs_ok(r,c,q)]; print('pairs',len(P),flush=True)
with Pool(j) as p: Z=p.map(go,P,chunksize=16)
left=[(a[0],a[1]) for a,z in zip(P,Z) if not z]; print('left after star LP',len(left)); [print('  ',dict(Counter(r)),'|',dict(Counter(c))) for r,c in left[:12]]
