"""Control for the path comparison. No assertion of network feasibility."""
if not __debug__:
    raise RuntimeError('Assertions required')
from fractions import Fraction as F
z=F(1,7); q=F(4,5); w=q*q
m=5; low=2*w; high=3*w
credit=(1-q)*(2*q-1)/3+z*z*(1-w)/high
move=(w-z)**2*(1/low-1/high)
value=2*(credit+move)
for j in range(1,m+1):
    u=(1/high if j==1 else 1/low)+(1/high if j==m else 1/low)
    a=low-w*w*u
    b=1-z-w*z*u
    assert a>0 and b*w/a>z
    value+=b*b/a+z*z*u-(3-4*z+z*z-2*q)
assert value<0
print('one-neighbour optimum on relaxed input',value)
variance=F(35*(2*7-6),12*6)
assert 6*q**3<variance
print('fails necessary network variance',6*q**3,'<',variance)
