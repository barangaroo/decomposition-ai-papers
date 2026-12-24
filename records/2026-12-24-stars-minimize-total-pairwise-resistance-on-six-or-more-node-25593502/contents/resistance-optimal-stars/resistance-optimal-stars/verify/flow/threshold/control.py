"""An obstruction to retaining unit amplitude and cost in the path estimate."""
if not __debug__:
    raise RuntimeError('Assertions required')
from sympy import Matrix,Rational as Q

def control():
    assert 6**49*7**25>5**49*10**25
    r,s=Q(4,5),Q(2,3)
    x,z=Q(7,10),Q(1,7)
    u,v,D=r*r,s*s,3*x
    E=Matrix([[D,-u,0,0],[-u,u+v,-v,0],[0,-v,v+u,-u],[0,0,-u,D]])
    F=Matrix([[-z,-z],[1-z,-z],[-z,1-z],[-z,-z]])
    assert all(E[:j,:j].det()>0 for j in range(1,5))
    cost=lambda t:t-t*(1-t)/49
    target=3-4*z+z*z
    gain=-u+(u-z)**2/(u+v)+(-1+x-u+(2*z-z*z)*u/x)/3
    answer=(F.T*E.inv()*F).trace()-2*target+2*(2*cost(r)+cost(s))+2*gain
    assert answer==Q(-23032820819,7219615057200)
    # The two columns are symmetric under exchanging the endpoints.
    # In the sum and difference basis each linear solve has dimension two.
    def pair(g,h,k):
        # Variables on the outer and inner vertices. The inner diagonal is k.
        assert D*k>u*u
        return (k*g*g+2*u*g*h+D*h*h)/(D*k-u*u)
    opt=pair(-2*z,1-2*z,u)+pair(0,1,u+2*v)
    assert opt==(F.T*E.inv()*F).trace()
    print('unit-trial upper bound',answer)
if __name__=='__main__':control()
