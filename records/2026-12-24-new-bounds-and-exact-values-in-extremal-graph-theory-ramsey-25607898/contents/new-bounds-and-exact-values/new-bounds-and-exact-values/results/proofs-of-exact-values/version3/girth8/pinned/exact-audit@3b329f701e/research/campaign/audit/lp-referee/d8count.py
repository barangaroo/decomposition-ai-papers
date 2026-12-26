import sys; sys.path.insert(0,sys.argv[1]); sys.argv=['x']; import runV
from collections import Counter
A=runV.allcases(); own=[]
for S,r,rd in A:
    pts=[]                                   # own: build the points of the 8 lines: one per member of S, the rest single
    lines={l:[] for l in range(8)}
    for i,s in enumerate(S):
        for l in s: lines[l].append(i)
    n=len(S)
    for l in lines:
        while len(lines[l])<4: lines[l].append(n); n+=1
    fan={l:sum(len(S[p])-1 for p in lines[l] if p<len(S)) for l in lines}; B=fan[r]+2*sum(d-3 for d in rd); meets={l:fan[l]>0 for l in lines}
    if meets[r]: continue
    top=sum(d-3 for d in rd)+sum(((B-1 if meets[l] else B)-fan[l])//2 for l in lines if l!=r)+2*(26-n)
    if top<14: own.append((S,r,rd,top))
print('cases',len(A),'void own',len(own),'theirs',sum(map(runV.void,A)),'same',{x[:3] for x in own}=={c for c in A if runV.void(c)}); [print(' ',runV.name(x[:3]),'room',x[3]) for x in own]
