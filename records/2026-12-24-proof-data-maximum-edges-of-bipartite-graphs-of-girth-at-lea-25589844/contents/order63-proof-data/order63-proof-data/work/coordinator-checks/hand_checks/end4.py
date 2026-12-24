import io,contextlib
from itertools import combinations, product
from collections import Counter
src=open('finite.py').read().split("# choose 3 a's")[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src)
for r in (0,1,2):
    print(r,Counter((sum(B[j][0]=="p" and B[j][2] in dig for j in g[1]),sum(B[j][0]=="p" and B[j][2] in ch for j in g[1]),len(g[2])) for g in good if g[0]==r), "all covers",sum(sum(B[j][0]=="w" for j in c)==r for c in covers))
R1=[g for g in good if g[0]==1]
print("two r=1 points on different quads: shared 5-blocks",Counter(len(g[1]&k[1]) for g,k in combinations(R1,2) if g[2]!=k[2]))
# author's finish: ignore the A-clash and the pairwise conditions except those he uses; caps only
cap=[1 if b[0]=="w" else 2 for b in B]
def finish(pairwise_v):
    sols=0
    for a in product(*[[g for g in R1 if g[2]==(i,)] for i in range(3)]):
        use=Counter(j for g in a for j in g[1])
        if any(use[j]>1 for j in use if B[j][0]=="w"): continue
        def go(k,st,use,qs,ch):
            nonlocal sols
            if k==5:
                if len(qs)==3 and all(use[j]==cap[j] for j in range(len(B))): sols+=1
                return
            for i in range(st,len(good)):
                g=good[i]
                if set(g[2])&qs or any(B[j][0]=="w" and use[j] for j in g[1]): continue
                if pairwise_v and any(len(g[1]&x[1])>1 for x in ch): continue
                go(k+1,i,use+Counter(g[1]),qs|set(g[2]),ch+[g])
        go(0,0,use,set(),[])
    return sols
print("author finish: v-pairs unconstrained",finish(False),"; v-pairs share <=1",finish(True))
# 5-block counts
print("(3,1,1,1):",[(x,y,x+6*y) for x in range(20) for y in range(20) if x+y==19 and x==17],"needed",36-3-1)
print("(2,2,2,0):",[(a,b,g) for a in range(5) for b in range(20) for g in range(20) if a+b+g==19 and b+6*g==15])
print("K6 5-blocks:",[(a,b,g) for a in (5,) for b in range(21) for g in range(21) if a+b+g==20 and b+6*g==15])
