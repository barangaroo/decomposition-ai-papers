import sys,json; sys.argv=['x','23','25','122']
from gen_enum import *
import numpy as np
from scipy.optimize import linprog
sq={6:3,5:16,4:6}; ks,T=types(sq,22); K=3; pr=[(0,1),(0,2),(1,2)]
row=lambda t:list(t)+[C2(x) for x in t]+[t[i]*t[j] for i,j in pr]
M=[row(t) for t in T]; rhs=[k*sq[k] for k in ks]+[C2(sq[k]) for k in ks]+[sq[ks[i]]*sq[ks[j]] for i,j in pr]
A=-np.hstack([np.ones((len(T),1)),np.array(M,float)]); out=[]
for n,t in enumerate(T):
    b=np.zeros(len(T)); b[n]=-1
    r=linprog([23]+rhs,A_ub=A,b_ub=b,bounds=[(None,None)]*4+[(0,None)]*6,method='highs')
    D=5040*1000; w=[round(x*D) for x in r.x[1:]]; w=[x if i<3 else max(x,0) for i,x in enumerate(w)]
    v=[sum(x*y for x,y in zip(w,m)) for m in M]; a=-min(v)
    tot=a*23+sum(x*y for x,y in zip(w,rhs)); Ft=a+v[n]
    ub=tot//Ft; out.append(dict(type=list(t),alpha=a,w=w,ub=ub)); print(t,ub,round(r.fun,3))
json.dump(out,open('ub.json','w'))
