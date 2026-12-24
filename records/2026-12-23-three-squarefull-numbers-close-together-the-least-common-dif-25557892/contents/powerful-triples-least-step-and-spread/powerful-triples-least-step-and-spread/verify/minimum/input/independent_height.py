"""Second cutoff calculation. Integer/rational lower log table and jumps at reciprocal endpoints."""
if not __debug__:
    raise SystemExit('Assertions required')
from fractions import Fraction as F
from functools import cache
import itertools
from pathlib import Path
@cache
def lg(x):
    x=F(x)
    assert x>0
    if x<1: return -lg(1/x)
    if x>2:return lg(2)+lg(x/2)
    # -ln(1-t) at t<=1/2. Error < 2^(-88) on this interval.
    a=1-1/x
    b=F(0)
    for i in range(90,0,-1):b=a*(b+F(1,i))
    # Keep rational size small. Error < 2e-22 for each such call before power-of-two reduction.
    return F(int(b*10**22),10**22)
def T(x):
    assert x==0 or F(1,10**6)<=x<=10**6
    return x*lg(x) if x else 0
def order(x):
    return sum(a for y,a in zip(P,J) if y<x)
P=[F(100,k) for k in [968,882,613,485,170,100]]
J=[1,1,-1,1,-1,-1]
R=-sum(a*x for x,a in zip(P,J))
L=1-P[0]
K=3*R-2*L
C=sum(-a*(2*order(x)+a)*T(x) for x,a in zip(P,J))
C+=sum(a*b*T(y-x) for (x,a),(y,b) in itertools.combinations(zip(P,J),2))
# Gamma>2.41507 suffices.
C=(C-F(241507,100000)*K)/2
D=sum(a*b*T(y+x) for x,a in zip(P,J) for y,b in zip(P,J))/4
contacts=F(0)
for q,p in ((2,2),(3,3),(4,2),(8,2),(9,3)):
    points=sorted(set(P+[u/q for u in P]))
    for a,b in zip(points,points[1:]):
        x=(a+b)/2
        contacts+=(b-a)*order(x)*order(q*x)*lg(p)/2
E=(C+D+contacts+K*lg(12)/4)/(2*R)
assert E+F(1,10**12)<F(13646,100000)
assert (R-L)/R<F(32504,100000)

# Integrate directly in reciprocal frequency. Use the minimizer halfway between each change.
rates=[]
for w0,d in [(1787,F(1,2)),(1891,F(2,3)),(2160,F(1))]:
    w=F(w0,10000)
    bends=sorted(set(P+[w/d,w,w/(2-d)]))
    result=-w*lg(2)
    for a,b in zip(bends,bends[1:]):
        t=(a+b)/2
        k=order(t)
        if k==0:continue
        choices=[(0,w),(F(2),-w)]
        if k==2:choices.append((d,F(0)))
        A,B=min(choices,key=lambda pair:pair[0]+pair[1]/t)
        result+=(A*(b-a)+B*lg(b/a))*k/2
    rates.append(result/R-F(1,10**12))
assert rates[0]>F(10148,100000) and rates[1]>F(11959,100000) and rates[2]>F(12967,100000)
alpha=F(1812,100000)
c=alpha+F(1,12)
th=F(32504,100000)
for m in range(2,101):
    ask=m*c+3*alpha*(m%2)
    assert m*rates[m>2]>ask
    assert (m-1)*rates[m>2]+th/2>ask
    assert (m-1)*rates[2]+F(1,10)>ask
def bound(l,D):
    cost=F(14156,100000)
    if D%2:cost+=lg(2)*(F(1,12)+(th if l==2 else F(1,10)))
    if D%3:cost+=lg(3)*th/(1 if l==3 else 2)
    j=2
    while D>1:
        if D%j==0:
            r=1
            D//=j
            while D%j==0:r+=1;D//=j
            cost+=th*lg(j)*F(6+(j==2)+3*(j==3)-r,6)
        j+=1
    return max(48,1+int((cost+F(1,10**12))/(alpha*lg(2))))
def check(file):
    data=[tuple(map(int,row.split())) for row in file.read_text().splitlines()]
    assert data==[(l,d,bound(l,d)) for l in (1,2,3) for d in range(1,24) if l*l*d<24]
if __name__=='__main__':
    check(Path(__file__).with_name('bits.txt'))
    print('Independent jump integral and 30 cutoff rows agree')
