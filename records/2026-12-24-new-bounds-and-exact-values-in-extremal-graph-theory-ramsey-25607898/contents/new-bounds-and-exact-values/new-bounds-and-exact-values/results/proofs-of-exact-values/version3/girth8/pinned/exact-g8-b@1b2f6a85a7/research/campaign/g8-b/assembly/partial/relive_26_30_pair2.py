"""Exact re-derivation: starting from the cake_lpr-verified types of the ledger, remove types of row degree 5 only by integer Farkas steps
(also trying every other type to a fixpoint would only shrink the list further).  Writes steps for the final certificate."""
import csv,json,sys,time,bounds,nbhd_lp as L
from run_rooted import pairs,fmt
m,n,e,line=26,30,96,2; R,C=pairs(m,n,e)[line]; V,K,h,A=L.model(R,C,m,n,e); nm={(('row','col')[v[0]],v[1],fmt(v[2])):i for i,v in enumerate(V) if v[0]!='slack'}
zero={nm[r['side'],int(r['D']),r['type']] for r in csv.DictReader(open('ad_26_30_96.csv')) if int(r['pair'])==line and r['verdict']=='s VERIFIED UNSAT'}
want={l.strip()[6:] for l in open('live_2.txt') if l.startswith('row 5 ')}; steps=[]; T5=[i for i,v in enumerate(V) if v[0]==0 and v[1]==5]; print(len(V),'types',len(T5),'of row degree 5; ledger',len(zero),flush=True)
others=[i for i,v in enumerate(V) if v[0]!='slack' and i not in T5]; t0=time.time()
def sweep(I):
    k=0
    for i in I:
        if i in zero: continue
        y=L.farkas(V,K,h-A[:,[i]].toarray().ravel(),A,zero)
        if y is not None: s,D,ty=V[i]; steps.append([('row','col')[s],D,fmt(ty),[[list(a),b] for a,b in zip(K,y) if b]]); zero.add(i); k+=1
    return k
while True:
    a=sweep(T5); left={fmt(V[i][2]) for i in T5 if i not in zero}; print('row-5 left',len(left),'extra vs list',len(left-want),'steps',len(steps),'%.0fs'%(time.time()-t0),flush=True)
    if not left or L.farkas(V,K,h,A,zero) is not None or time.time()-t0>900: break
    b=sweep(others); print('others removed',b,'%.0fs'%(time.time()-t0),flush=True)
    if a+b==0: break
y=L.farkas(V,K,h,A,zero); json.dump(dict(pair=line,R=R,C=C,steps=steps,y=[[list(a),b] for a,b in zip(K,y) if b]) if y is not None else None,open('cert_2.json','w'))
print('RELIVE END','CLOSED' if y is not None else 'open','row-5 left',len(left),sorted(left))
