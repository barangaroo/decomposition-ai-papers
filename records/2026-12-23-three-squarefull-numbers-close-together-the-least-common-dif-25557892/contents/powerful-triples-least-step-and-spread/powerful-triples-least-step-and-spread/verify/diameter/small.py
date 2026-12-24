"""Direct control for triples of powerful numbers."""
from math import isqrt
import sys
def cases(N):
    units=set()
    for v in range(1,1+int(N**(1/3))+1):
        units.update(v**3*u*u for u in range(1,isqrt(N//(v**3))+1))
    values=sorted(units)
    triples=[(x,y,z) for x,y,z in zip(values,values[1:],values[2:]) if z-x<=12]
    print(N,len(values),len(triples),triples[:22])
if __name__=='__main__':cases(int(sys.argv[1]))
