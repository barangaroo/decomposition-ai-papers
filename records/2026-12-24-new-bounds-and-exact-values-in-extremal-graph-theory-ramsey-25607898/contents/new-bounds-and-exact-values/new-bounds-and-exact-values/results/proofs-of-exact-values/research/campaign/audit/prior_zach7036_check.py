"""Rebuild ER_11 minus the 21 points printed in zach7036/ramsey-c4-stars-102-103 (STUDY.md 7.1, commit 7e77374, 8 Aug 2026); own arithmetic."""
q=11
P=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
D={(1,1,1),(1,1,10),(1,2,0),(1,2,2),(1,2,3),(1,2,8),(1,2,9),(1,3,7),(1,4,3),(1,5,0),(1,5,4),(1,5,5),(1,5,6),(1,7,5),(1,7,6),(1,8,9),(1,9,4),(1,9,7),(1,10,1),(0,1,1),(0,1,10)}
V=[p for p in P if p not in D]; A=[{j for j,r in enumerate(V) if r!=p and sum(x*y for x,y in zip(p,r))%q==0} for p in V]
print('deleted',len(D),'vertices',len(V),'min degree',min(map(len,A)),'max common neighbours',max(len(A[i]&A[j]) for i in range(len(V)) for j in range(i)))
