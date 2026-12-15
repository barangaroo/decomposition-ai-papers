# Independent exact verification of the integer upper-bound schemes (audit code).
import json,sys
import os; P=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','data','upper')+'/'
from liftcheck import poly_tensor
def check(fn,T,dims):
    d=json.load(open(P+fn)); terms=d['terms']
    assert all(isinstance(x,int) for t in terms for k in 'abc' for x in t[k])
    na,nb,nc=dims
    S=[[[sum(t['a'][i]*t['b'][j]*t['c'][k] for t in terms) for k in range(nc)] for j in range(nb)] for i in range(na)]
    ok = S==T
    mx=max(abs(x) for t in terms for k in 'abc' for x in t[k])
    print(fn,'rank',len(terms),'max|coef|',mx,'exact over Z:',ok)
    assert ok, f"Verification failed for {fn}"
# x^4+1: x^4=-1
check('x4p1_r9_zt_scheme.json', poly_tensor(4,[-1,0,0,0]),(4,4,4))
check('cbrt2_r6_z_scheme.json', poly_tensor(3,[2,0,0]),(3,3,3))
check('y4m2_r9_z_scheme.json', poly_tensor(4,[2,0,0,0]),(4,4,4))
check('y5m2_r13_z_scheme.json', poly_tensor(5,[2,0,0,0,0]),(5,5,5))
# symmetric 2x2: A=[[a0,a1],[a1,a2]], B likewise, C=AB row-major (c00,c01,c10,c11)
def ss():
    T=[[[0]*4 for _ in range(3)] for _ in range(3)]
    A=lambda i,j:[0,1,2][[ [0,1],[1,2] ][i][j]]
    for i in range(2):
        for k in range(2):
            for j in range(2):
                T[[[0,1],[1,2]][i][j]][[[0,1],[1,2]][j][k]][2*i+k]+=1
    return T
check('222ss_r6_zt_scheme.json', ss(),(3,3,4))
