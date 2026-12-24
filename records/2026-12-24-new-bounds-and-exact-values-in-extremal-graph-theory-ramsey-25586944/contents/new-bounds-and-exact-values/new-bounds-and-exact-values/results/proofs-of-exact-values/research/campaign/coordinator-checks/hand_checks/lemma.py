# lemma 25 pts, 154: enumerate block-size surpluses, degree excess, with pair-packing bound
from itertools import product
C2=lambda a:a*(a-1)//2
h=lambda k:(k-4)*(k-5)//2
assert all(C2(k)==4*k-10+h(k) for k in range(26))
surv=[]
def parts(s,mx):
    if s==0: yield ();return
    for x in range(min(s,mx),0,-1):
        for r in parts(s-x,x): yield (x,)+r
def maxtrace(bl,A,pairs):
    # max sum w*a over small blocks, sum C2(a)<=pairs, a<=min(size,A)
    best={0:0}
    for k in bl:
        nb={}
        for p,v in best.items():
            for a in range(0,min(k,A)+1):
                q=p+C2(a)
                if q<=pairs: nb[q]=max(nb.get(q,-1),v+a*(5-k))
        best=nb
    return max(best.values())
for x in product(*[range(4//h(k)+1) for k in (0,1,2,3,6,7)]):
    H=sum(a*h(k) for a,k in zip(x,(0,1,2,3,6,7)))
    if H>4: continue
    x0,x1,x2,x3,x6,x7=x; D=4-H
    x4=6+x6+2*x7-2*x3-3*x2-4*x1-5*x0
    if x4<0 or x7: continue   # x7 handled by hand
    bl=[4]*x4+[3]*x3+[2]*x2+[1]*x1+[0]*x0
    for n5 in range(26):
        if n5 and not(x6>=4-D): continue
        for ex in parts(4+n5,4+n5) if n5<=3 else []:
            if len(ex)+n5>25: continue
            if n5>=2 and D<4: 
                # each deg-5 pt: t=4-u+w>=4-D; count: t<=x6, pairs of 5-points share<=1 block
                pass
            need=4*sum(ex)
            if maxtrace(bl,len(ex),C2(len(ex)))>=need: surv.append((dict(x2=x2,x3=x3,x4=x4,x6=x6),'D',D,'n5',n5,'ex',ex,'need',need,'max',maxtrace(bl,len(ex),C2(len(ex)))))
        if n5>3: 
            pass
for s in surv: print(s)
