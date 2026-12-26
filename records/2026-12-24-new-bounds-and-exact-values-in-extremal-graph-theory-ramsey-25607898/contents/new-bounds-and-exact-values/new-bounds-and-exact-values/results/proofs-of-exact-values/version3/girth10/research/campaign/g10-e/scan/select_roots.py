"""Order only, no proof: a small set of low-slack roots whose refutation makes the LP of a pair (2^11 3^20 x RPROFILE, (27,31)@82) infeasible.
select_roots.py PLANDIR CHECKPOINT RPROFILE("2:3,3:20,4:4") [root type to avoid, "3,3"]   prints FIRST_IDX for pairs.py (idea: g10-theory)"""
import sys,json; sys.path.insert(0,sys.argv[1])
import pairs as Q
from collections import Counter
import os; S=os.path.dirname(os.path.abspath(__file__))+'/ledger2731/'; rp={int(x.split(':')[0]):int(x.split(':')[1]) for x in sys.argv[3].split(',')}
U={}
for x,y,v in json.loads(open(S+'pairs_g8a.jsonl').readline())['assumes']: U[x,y]=U[y,x]=v
c=Q.RCell(27,31,82,U,{2:11,3:20},rp)
d={x['config'] for x in json.load(open(sys.argv[2]))['refuted']}
T=lambda i:c.ty[c.cf[i][0]][1]; f=lambda i:4.0**c.cf[i][2]
ex={i for i in range(len(c.cf)) if T(i)==tuple(map(int,sys.argv[4].split(',')))} if len(sys.argv)>4 else set()
g=lambda i: 1e9 if i in ex else f(i)
sel=[]; cur=set(d); lv=c.live(cur)
while True:
    r=c.lp(lv,g)
    if r[0]!='feas': print('LP',r[0]); break
    best=max(r[1],key=lambda i:(len(lv)-len(c.live(cur|{i})))/g(i)); sel.append(best); cur.add(best); lv=c.live(cur)
print(len(sel),'roots', Counter((T(i),c.cf[i][2]) for i in sel)); 
# prune: drop roots that are not needed
for i in sorted(sel,key=g,reverse=True):
    t=c.live(d|set(sel)-{i})
    if c.lp(t,g)[0]!='feas': sel.remove(i)
print('pruned',len(sel),[(i,T(i),c.cf[i][2]) for i in sel]); print('FIRST_IDX='+','.join(map(str,sel)))
