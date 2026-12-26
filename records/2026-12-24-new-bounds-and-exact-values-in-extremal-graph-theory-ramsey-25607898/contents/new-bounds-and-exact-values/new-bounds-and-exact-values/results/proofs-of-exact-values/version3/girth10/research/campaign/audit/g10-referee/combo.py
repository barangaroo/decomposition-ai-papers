#!/usr/bin/env python3
"""combo.py THEORYDIR COMBODIR : own check of the case split in g10-a's proof of ex(23,32) <= 75 (combo_23_32, 3f81211).
Own: bound table, configuration list, live sets, list of cases, certificates (python integers), distributions, comparison with the list of cubes.  local.py only translates configuration numbers.
Not checked here: the 840 refutations, the cubes and their encoder."""
import sys,os,json,csv,re
from collections import Counter
TD,CD=map(os.path.abspath,sys.argv[1:3]); z=json.load(open(CD+'/roots_840.json')); key,sat=z['key'],z['sat']
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cfg.py')).read(); tmp='/tmp/combo_%d.json'%os.getpid()
json.dump(dict(m=23,n=32,e=76,ex=75,prior=key[1]),open(tmp,'w')); sys.argv=['cfg.py',TD,tmp]; exec(src[:src.index("two=Z['mode']")]); os.remove(tmp)
c=local.Cell(23,32,76,UT); ct=lambda k,j:tuple(sorted(tuple(c.ty[u][1]) for u in c.members((k,j)))); th=[(tuple(c.ty[t][1]),tuple(sorted(ct(*q) for q in ch))) for t,ch,_ in c.cf]; me=Side(23,32)
print('configurations: mine',len(me.F),'theirs',len(th),'recorded',key[3],'mine not on theirs',len(me.F-set(th)),'theirs not on mine',len(set(th)-me.F))
assert key[0]==76 and len({r['config'] for r in sat})==len(sat) and all(r['side']==0 and r['verdict']=='s VERIFIED UNSAT' and 0<=r['after']<=i for i,r in enumerate(sat))
ks=sorted({r['after'] for r in sat}); ks=ks[::max(1,len(ks)//40)]; bad=sum(bool(live1(me.F-{th[r['config']] for r in sat[:k]})-live1(set(th)-{th[r['config']] for r in sat[:k]})) for k in ks); print('refuted roots',len(sat),'; sampled values of after',len(ks),'; my live set not inside theirs',bad)
L=live1(me.F-{th[r['config']] for r in sat}); p=lambda t:sum(t)-len(t); Qs={q for _,g in L for q in g}; sizes={len(q) for q in Qs}; ps={p(t) for t,_ in L}; types=sorted({t for t,_ in L}); print('live',len(L),'column sizes',sizes,'p values',ps,'row types',types); assert sizes=={2,3}
c3=76-2*32; c2=32-c3; tot=c2*2*1+c3*3*2; cases=[(a,b,23-a-b) for a in range(24) for b in range(24-a) if 4*a+5*b+6*(23-a-b)==tot]; assert ps<={4,5,6}; print('columns of size 3, 2:',c3,c2,'; sum of p',tot,'; cases',len(cases),cases[0],cases[-1])
D3=lambda l:{(tuple(c.ty[t][1]),ct(k,j)):v for t,k,j,v in l}
def valid(a,b,de,LL):               # a: function of the row type
    return all(a(t)+sum(de.get((t,q),0) for q in g)<=0 for t,g in LL) and all(b[len(q)]-sum(de.get((u,q),0) for u in q)<=0 for q in {q for _,g in LL for q in g})
done=set()
for x in json.load(open(CD+'/certs.json')):
    kc={int(k):v for k,v in x['profile'].items()}
    d={int(s.split('x')[0]):int(s.split('x')[1]) for s in x['case'].split(';')}
    if kc!={3:c3,2:c2} or set(d)-{4,5,6}: continue                      # belongs to the second derivation only
    v=tuple(d.get(i,0) for i in (4,5,6)); LL=live1({f for f in L if d.get(p(f[0]),0) and all(d.get(p(u),0) for q in f[1] for u in q)}); F=x['farkas']
    if isinstance(F,str): ok=not LL
    else: a={int(k):w for k,w in F['a'].items()}; b={int(k):w for k,w in F['b'].items()}; ok=valid(lambda t:a[p(t)],b,D3(F['delta']),LL) and sum(a[i]*n for i,n in d.items())+b[2]*c2+b[3]*c3>0
    assert ok and v in cases,(x['case'],ok); done.add(v)
rest=[v for v in cases if v not in done]; print('cases closed by certificate',sorted(done),'; left',rest)
T=json.load(open(CD+'/typecerts.json')); names=[tuple(t) for _,t in T['types']]; assert sorted(names)==types; G=[]
for x in T['certs']:
    a=dict(zip(names,x['a'])); b={2:x['b'][0],3:x['b'][1]}; assert all(type(v) is int for v in [*a.values(),*b.values()]) and valid(a.get,b,D3(x['delta']),L); G.append((a,b))
print('type certificates valid',len(G)); need=set(); total=0
for v in rest:
    out=[]
    def rec(i,n,r,s2,s3):
        if min(r)<0 or s2<0 or s3<0: return
        if i==len(types):
            if not any(r) and s2==s3==0: out.append(tuple(n))
            return
        t=types[i]
        for k in range(24):
            q=list(r); q[p(t)-4]-=k
            if q[p(t)-4]<0: break
            rec(i+1,n+[k],q,s2-k*t.count(2),s3-k*t.count(3))
    rec(0,[],list(v),2*c2,3*c3); keep=[n for n in out if not any(sum(a[t]*k for t,k in zip(types,n))+b[2]*c2+b[3]*c3>0 for a,b in G)]; total+=len(out); print('case',v,'distributions',len(out),'left',len(keep)); need|={(v,frozenset(((t.count(2),t.count(3)),k) for t,k in zip(types,n) if k)) for n in keep}
norm=lambda w,s:(tuple({int(x.split('x')[0]):int(x.split('x')[1]) for x in w.split(';')}.get(i,0) for i in (4,5,6)),frozenset((tuple(map(int,x.split('x')[0].split('.'))),int(x.split('x')[1])) for x in s.split(';')))
R=list(csv.DictReader(open(CD+'/list119.csv'))); lst={norm(r['pdist'],r['types']):int(r['index']) for r in R}; assert len(lst)==len(R)
ver=set()
for f in ('runs119_a.csv','runs119_b.csv'):
    for r in csv.reader(open(CD+'/'+f)):
        if r[0]=='cube' and r[1]=='/'.join(['3']*12) and r[7]=='s VERIFIED UNSAT' and len(r[4])==len(r[5])==64: ver.add(norm(r[2],r[3]))
sub={}
for r in csv.reader(open(CD+'/sub.csv')):
    if r[6]=='s VERIFIED UNSAT' and len(r[3])==len(r[4])==64: sub.setdefault((int(r[0]),int(r[2])),set()).add(int(r[1]))
split={i for (i,n),v in sub.items() if v>=set(range(-1,n))}; byi={i:k for k,i in lst.items()}
print('distributions',total,'; need a cube',len(need),'; equal to list119:',need==set(lst)); print('verified directly',len(ver&need),'; split with all subcubes and cover',sorted(split),'; open',len(need-ver-{byi[i] for i in split}))
print('COVERAGE PASS' if need==set(lst) and not need-ver-{byi[i] for i in split} and not bad else 'COVERAGE FAIL')
