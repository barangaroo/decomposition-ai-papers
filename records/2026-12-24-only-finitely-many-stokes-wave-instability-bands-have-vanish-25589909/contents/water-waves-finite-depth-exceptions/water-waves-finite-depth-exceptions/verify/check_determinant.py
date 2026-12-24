"""Independent second computation of Table 2: ball arithmetic (python-flint / Arb).

The top harmonics are recomputed from the Stokes expansion (Bernoulli's law) rather
than taken from published formulas, and the coefficient is obtained as a bordered
determinant instead of a path sum. The recomputed coefficients P, A are one half of the
top harmonics p_l^[l], a_l^[l] of arXiv:2501.01390 (a different normalization of the Stokes
expansion); the bordered determinant and the final normalization -det/(2 sqrt(ab) den)
compensate, so the output is beta_1^(p)(h) itself. The asserted intervals are those of
check_intervals.py, in units of 10^(-power). No root count is inferred.
Requires python-flint (tested with 0.9.0).
Usage: python3 check_determinant.py [--geometry | --ordering | --phase]  (mutants)
"""
import sys
from flint import arb, arb_mat, ctx
if not __debug__:
    raise RuntimeError('do not disable assertions')
ctx.prec=456
def multiply(F,G,n):
    return sum(F[i]*G[n-i] for i in range(n+1))
def harmonics(h,p,c):
    one=arb(1)
    C=c*c
    L=[0]+[n/(n*h).tanh() for n in range(1,p+1)]
    Y=[0,one/2]+[0]*(p-1)
    K=[one]+[0]*p
    H=[0]*(p+1)
    J=[one]+[0]*p
    for n in range(1,p+1):
        remainder=multiply(K,K,n)-multiply(H,H,n)
        if n>1:
            den=2*(C*L[n]-1)
            assert den>0
            Y[n]=(2*multiply(Y,J,n)-C*remainder)/den
        K[n]=L[n]*Y[n]
        H[n]=n*Y[n]
        J[n]=2*K[n]+remainder
        assert (C*J[n]-2*multiply(Y,J,n)).contains(0)
    R=[one]+[-2*y/C for y in Y[1:]]
    if '--geometry' in sys.argv:R[1]=-R[1]
    P=[c*v for v in R]
    dHR=[n*multiply(H,R,n) for n in range(p+1)]
    A=[one]+[0]*p
    for n in range(1,p+1):
        assert multiply(R,J,n).contains(0)
        A[n]=-C*multiply(R,dHR,n)-multiply(A,K,n)
    return P,A
def evaluate(p,h):
    c=h.tanh().sqrt()
    def freq(y):
        return (y*(h*y).tanh()).sqrt()
    def g(y):
        return freq(y)+freq(y+p)-p*c
    lo,hi=arb(0),arb(p*p)
    assert g(lo)<0<g(hi)
    for _ in range(330):
        m=(lo+hi)/2
        if g(m)<0:lo=m
        else:
            assert g(m)>0
            hi=m
    x=lo.union(hi)
    a=freq(x)
    b=freq(x+p)
    assert (a+b-p*c).contains(0)
    P,A=harmonics(h,p,c)
    M=arb_mat(2*p-1,2*p-1)
    den=arb(1)
    for j in range(1,p+1):
        n=x+j
        start=2*j-2
        if j<p:
            d=j*c-a
            w=n*(h*n).tanh()
            M[start,start+1]=d
            M[start,start+2]=w
            M[start+1,start+1]=1
            M[start+1,start+2]=d
            den*=d*d-w
        for i in range(j):
            front=P[j-i]*n
            base=A[j-i]
            back=P[j-i]*(x+i)
            if '--ordering' in sys.argv:front,back=back,front
            if i==0:
                front=front*a
                base=base*a+back
                back=0
            col=max(0,2*i-1)
            if j==p:
                M[start,col]=front-b*base
                if i:M[start,col+1]=-b*back
            else:
                M[start,col]=front
                M[start+1,col]=base
                if i:M[start+1,col+1]=back
    ans=-M.det()/(2*(a*b).sqrt()*den)
    if '--phase' in sys.argv:ans=-ans
    return ans
samples=[
    [2,"1.8493",10,-54011],
    [2,"1.8495",10,49758],
    [3,"0.8205",10,-3512950],
    [3,"0.8208",10,3841414],
    [4,"0.5665",10,-144238933],
    [4,"0.5668",10,180231154],
    [4,"1.2558",10,397161],
    [4,"1.2561",10,-286560],
    [2,"1.849404083750567105290924951589",33,-8],
    [2,"1.849404083750567105290924951590",33,44],
    [4,"1.255974173322374003745061112024",33,43],
    [4,"1.255974173322374003745061112025",33,-185],
    [4,"1.255969",14,117882251],
]
assert sorted((p,h) for p,h,_,_ in samples)==[(2,"1.8493"),(2,"1.849404083750567105290924951589"),(2,"1.849404083750567105290924951590"),(2,"1.8495"),(3,"0.8205"),(3,"0.8208"),(4,"0.5665"),(4,"0.5668"),(4,"1.2558"),(4,"1.255969"),(4,"1.255974173322374003745061112024"),(4,"1.255974173322374003745061112025"),(4,"1.2561")]

count=0
for p,h,power,left in samples:
    b=evaluate(p,arb(h))
    assert left<b*10**power<left+1,(p,h,b)
    print(p,h,b.str(16))
    count+=1
assert count==13
print(count,'independent determinant enclosures match the direct interval coefficients.')
