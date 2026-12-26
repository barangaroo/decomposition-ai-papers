import os,json,glob
import pairs as Q,hybrid as H
from collections import Counter
U=H.bounds();c=Q.RCell(27,31,82,U,{2:11,3:20},{2:4,3:18,4:5});ck=glob.glob(H.LEDGER+'/partial/*.json');d=set()
if ck: d={q['config'] for q in json.load(open(ck[0]))['refuted']}
L=c.live(d);ty=lambda i:c.ty[c.cf[i][0]][1];sl=lambda i:c.cf[i][2];print(len(d),len(L));print(sorted(Counter((ty(i),sl(i)) for i in L).items()))
for name,w in(('slack',lambda i:1+sl(i)),('exp',lambda i:4**sl(i))):
    dd=set(d);R=[]
    while True:
        X=c.live(dd);r=c.lp(X,lambda i:w(i))
        if r[0]!='feas':break
        # score: roots killed per cost among the LP support
        b=max(r[1],key=lambda i:(len(X)-len(c.live(dd|{i})))/w(i));R.append(b);dd.add(b)
        if len(R)>200:break
    print(name,len(R),r[0],sorted(Counter((ty(i),sl(i)) for i in R).items()),flush=True);json.dump(R,open('need_%s.json'%name,'w'))
for t in sorted({ty(i) for i in L}): X=c.live(d|{i for i in L if ty(i)==t});print(t,sum(ty(i)==t for i in L),'->',len(X),c.lp(X,lambda i:1)[0])
