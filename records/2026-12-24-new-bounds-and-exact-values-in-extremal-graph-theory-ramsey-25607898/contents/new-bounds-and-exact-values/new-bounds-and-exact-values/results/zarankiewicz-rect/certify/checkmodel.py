# independent check: parse cadical model, verify no 2x2 all-ones, count ones
import sys
from itertools import combinations
f,M,N=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
vals=set()
for line in open(f):
    if line.startswith('v '):
        vals.update(int(t) for t in line.split()[1:] if int(t)>0)
A=[[1 if (i*N+j+1) in vals else 0 for j in range(N)] for i in range(M)]
bad=0
for a,b in combinations(range(M),2):
    if sum(x&y for x,y in zip(A[a],A[b]))>1: bad+=1
print('edges',sum(map(sum,A)),'c4_violating_row_pairs',bad)
