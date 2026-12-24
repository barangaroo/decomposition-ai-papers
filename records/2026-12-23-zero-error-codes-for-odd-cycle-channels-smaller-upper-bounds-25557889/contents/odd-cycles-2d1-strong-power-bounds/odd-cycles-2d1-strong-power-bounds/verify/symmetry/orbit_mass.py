"""Independent signed-permutation orbit-size and admissibility counts."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from collections import Counter
from itertools import product
from math import factorial, prod
from free_kernels import BASE, PM, RAYS, all_classes, small_kernel_word

def generate_gl():
    for a,b,c,d in product(range(9),repeat=4):
        if (a*d-b*c)%3:
            yield tuple(PM[9*((a*x+b*y)%9)+(c*x+d*y)%9]
                        for x,y in product(range(9),repeat=2))

def check():
    gl=list(generate_gl())
    assert len(gl)==48*81
    census=Counter()
    for t in all_classes():
        cols=sorted(BASE+t)
        linear=sum(sorted(action[v] for v in cols)==cols for action in gl)
        equal=prod(factorial(n) for n in Counter(cols).values())
        stabilizer=linear*equal*2**cols.count(0)
        orbit,rem=divmod(2**5*factorial(5),stabilizer)
        assert rem==0
        ok=not small_kernel_word(cols)
        census[ok]+=orbit
    assert sum(census.values()) == ((3**5-1)*(3**5-3)//((3**2-1)*(3**2-3)))*3**6
    print('Admissible labelled subgroups',census[True],'; inadmissible',census[False])

if __name__=='__main__': check()
