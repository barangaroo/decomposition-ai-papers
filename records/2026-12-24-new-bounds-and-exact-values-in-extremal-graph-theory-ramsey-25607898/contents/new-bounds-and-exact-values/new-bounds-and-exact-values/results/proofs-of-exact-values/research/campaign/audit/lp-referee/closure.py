#!/usr/bin/env python3
"""closure.py DIR m n e [JOBS] : after lpcheck2.py (used_*.json) and capcheck.py (used_caps_*.json).  All SAT-refuted types a cell needs: those my LP check leaves open, plus, recursively, the types their root
caps lean on (my own lists).  For each: a verified ledger row, order, accepted caps, and the CNF hash rebuilt with the thread's encoder and the stored caps."""
import sys,os,csv,json,hashlib
from collections import Counter,defaultdict
from concurrent.futures import ProcessPoolExecutor
D=os.path.abspath(sys.argv[1]); m,n,e=map(int,sys.argv[2:5]); J=int(sys.argv[5]) if len(sys.argv)>5 else 2; t=f'{m}_{n}_{e}'; os.environ['G8BOUNDS']=f'{D}/minimal_{m}_{n}.csv'; sys.path.insert(0,D); sys.argv=sys.argv[:1]
import bounds,caps
from rooted import build
from run_rooted import pairs,dimacs
P=pairs(m,n,e); led={}
for i,x in enumerate(csv.DictReader(open(f'{D}/ad_{t}.csv'))):
    if x['verdict']=='s VERIFIED UNSAT': led.setdefault((int(x['pair']),x['side'],int(x['D']),x['type']),(i,x['cnf_sha'],x['opt'] or ''))
lean={(p,*q):(at,up,[(p,*y) for y in l]) for p,q,at,up,l in json.load(open(f'used_caps_{t}.json'))} if os.path.exists(f'used_caps_{t}.json') else {}
fm=lambda T:T if isinstance(T,str) else ' '.join('%d:%s'%(k,'.'.join(map(str,q))) for k,q in T)
start={(k,side,int(d),fm(T)) for k,r,c,side,d,T in json.load(open(f'used_{t}.json'))}; rc={}; kc={}
for k,r,c,*_ in json.load(open(f'used_{t}.json')): assert (list(r),list(c))==(list(P[k][0]),list(P[k][1]))
for f,o in (('rcaps',rc),('caps',kc)):
    if os.path.exists(f'{D}/{f}_{t}.jsonl'):
        for l in open(f'{D}/{f}_{t}.jsonl'): z=json.loads(l); o[(z['pair'],z['side'],z['D'],z['type']) if f=='rcaps' else z['pair']]=z['caps']
def sha(q):
    p,side,d,f=q; R,C=P[p]; i,h,opt=led[q]; ty=tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split()); rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]
    cp=rc[q] if 'r' in opt else kc[p] if 'k' in opt else []; cp=caps.oriented([(x[0],x[1],tuple(x[2]),x[3]) for x in cp],side); a=(R,C,d,ty,rq) if side=='row' else (C,R,d,ty,rt)
    return q,opt,hashlib.sha256(dimacs(*build(*a,cyc='c' in opt,blk='b' in opt,caps=cp)).encode()).hexdigest()==h
if __name__=='__main__':
    need=set(); todo=list(start); bad=[]
    while todo:
        q=todo.pop()
        if q in need: continue
        need.add(q)
        if q not in led: bad.append(('no verified row',q)); continue
        if 'r' in led[q][2]:
            if q not in lean: bad.append(('root caps not checked',q)); continue
            at,up,l=lean[q]
            if up>at or at!=led[q][0]: bad.append(('order',q))
            for y in l:
                if y in led and led[y][0]>=up: bad.append(('later row',q,y))
                todo.append(y)
    print('left open by the LP',len(start),'; with the rows root caps lean on',len(need),'; per pair',dict(sorted(Counter(q[0] for q in need).items()))); ok=Counter(); H=0
    with ProcessPoolExecutor(J) as ex:
        for q,opt,h in ex.map(sha,sorted(x for x in need if x in led)):
            ok[opt,h]+=1
            if not h: bad.append(('CNF hash',q))
    print('options and hash equal:',dict(ok)); json.dump(sorted(need),open(f'used_all_{t}.json','w')); print('PASS' if not bad else 'FAIL',bad[:4])
