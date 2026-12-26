import sys,time,json; a=sys.argv; sys.argv=['x']
from cnt import *; import sattype as Q
tag,k,idx,tl=a[1],a[2],int(a[3]),float(a[4])
U=sweep1.Led({tuple(map(int,q.split(','))):v for q,v in json.load(open(S+f'ub{tag}.json')).items()}); left=json.load(open(S+f'left{tag}.json'))
m,n=map(int,k.split(',')); print(len(left[k])); c,r=left[k][idx][:2]; print(cls(c),cls(r)); t=time.time()
sol,ok=enum(m,n,sum(c),c,r,U,400,'xy',30); print('sols',len(sol),ok,round(time.time()-t,1)); T0=time.time()
for s in sol:
    t=time.time(); f=Q.cnf(m,n,cls(c)[0],cls(r)[0],s,'few'); t1=time.time(); rc,_=Q.cad(f,tl); t2=time.time()
    if rc==0: rc,_=Q.cad(Q.cnf(m,n,cls(c)[0],cls(r)[0],s,'deg'),tl); 
    print(rc,round(t1-t,2),round(t2-t1,2),round(time.time()-t2,2),{str(k):v for k,v in s.items()} if rc!=20 else '',flush=True)
    if time.time()-T0>45: break
