from math import comb, factorial, prod
from fractions import Fraction
from second_step_check import s, step, target

def C(n,k):
    return comb(n,k) if n>=0 and n>=k else (-1)**k*comb(k-n-1,k) if n<0 else 0

def determinant(A):
    A=[[Fraction(x) for x in row] for row in A]
    n=len(A)
    result=1
    for i in range(n):
        u=next(j for j in range(i,n) if A[j][i] != 0)
        if u!=i:
            A[u],A[i]=A[i],A[u]
            result=-result
        pivot=A[i][i]
        result*=pivot
        for j in range(i+1,n):
            scale=A[j][i]/pivot
            for k in range(i+1,n):
                A[j][k]-=scale*A[i][k]
    return result

def direct(case,n):
    a,b,q,d = {5:(0,2,3,-1),6:(1,3,5,0),7:(5,2,0,1),8:(3,0,0,3),9:(2,1,0,0)}[case]
    return determinant([[2**(i+b)*C(i+4*j+a+q,4*j+a)+C(-i+4*j+d,4*j+a) for j in range(n)] for i in range(n)])

def want(case,n):
    factors=[]
    for i in range(1,n+1+(case==7)):
        if case==5:
            x=Fraction(i+3,4)
            factors.append(Fraction((2*i-1)*(4*i-3)*(4*i-1)*factorial(6*i-1),i*(i+1)*(i+2)*(3*i-1)*factorial(5*i-2))/prod(x+j for j in range(i)))
        elif case == 6:
            x=Fraction(i+2,4)
            factors.append(Fraction(8*(2*i-1)*(2*i+1)**2*(4*i-1)*(4*i+1)*factorial(6*i+1),(i+1)*(i+2)*(i+3)*(i+4)*factorial(5*i+1))/prod(x+j for j in range(i+1)))
        elif case == 7:
            x=Fraction(i,4)
            factors.append(Fraction((3*i-2)*factorial(6*i-6),8*factorial(5*i-5))/prod(x+j for j in range(i)))
        elif case == 8:
            x=Fraction(i+3,4)
            factors.append(Fraction(factorial(6*i-2),factorial(5*i-1))/prod(x+j for j in range(i-1)))
        else:
            x=Fraction(i+2,4)
            factors.append(Fraction(factorial(6*i-2),2*(2*i-1)*factorial(5*i-2))/prod(x+j for j in range(i-1)))
    return prod(factors)*(2 if case in (7,8) else 1)

def eval_step(data,v):
    power,multifac,affine=data
    return (
        Fraction(2)**int(power.subs(s,v))
        *prod(Fraction(factorial(int(x.subs(s,v))-1))**k for x,k in multifac)
        *prod(Fraction(int(x.subs(s,v)))**k for x,k in affine)
    )

for c in [5,6,7,8,9]:
    for n in range(1,17):
        assert direct(c,n)==want(c,n),(c,n)
    for r in range(9,13):
        for v in range(4):
            n=4*v+r
            assert eval_step(step(c,r),v)==want(c,n+4)/want(c,n),(c,n)
            if v<2:
                assert direct(c,n+4)/direct(c,n) == eval_step(step(c,r),v),(c,n)
print("80 exact base identities, 80 step evaluations, 40 step comparisons with direct binomial determinants")
