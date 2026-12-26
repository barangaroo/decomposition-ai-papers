#!/usr/bin/env python3
"""auditgap.py DIR : does g8-hard/audit.py notice a worthless ledger row that only a ROOT CAP leans on?  Works on data in memory, changes no file.
A finished pair of (26,34) is taken with a type A its certificate uses.  A row F with a made-up hash and verdict 'VERIFIED UNSAT' is put before A; A gets root caps that treat F as refuted, and the
matching CNF hash.  A sound audit must refuse, since F was never refuted."""
import sys,csv,json,hashlib
D=sys.argv[1]; sys.path.insert(0,D); sys.argv=sys.argv[:1]
import audit as U,caps,bounds
from rooted import build
from run_rooted import fmt,dimacs
m,n,e=26,34,105; led=list(csv.DictReader(open(f'{D}/ad_26_34_105.csv')))
fin={d['pair']:d for d in map(json.loads,open(f'{D}/farkas_26_34_105.jsonl'))}; done=0
for p,d in fin.items():
    dead={}
    for i,x in enumerate(led):
        if int(x['pair'])==p and x['verdict']=='s VERIFIED UNSAT': dead.setdefault((x['side'],int(x['D']),x['type']),(x['cnf_sha'],x['opt'] or '',i))
    if not dead: continue
    R,C=tuple(d['R']),tuple(d['C']); arg=lambda dd:(m,n,e,R,C,d['y'],dd,d.get('steps',[]),'nbhd')
    r=U.chk(arg(dead)); print('pair',p,'as stored:',r[2:])
    V,K,h,A=U.L.model(list(R),list(C),m,n,e); nm={(('row','col')[v[0]],v[1],fmt(v[2])):v for v in V if v[0]!='slack'}
    for a in dead:
        rest={q:z for q,z in dead.items() if q!=a}
        if U.chk(arg(rest))[2]=='ok': continue                       # a is not used
        for f in nm:                                                 # F: any other type whose removal changes some cap of A
            if f in dead or f[:2]==a[:2] and f[2]==a[2]: continue
            root=(int(a[0]=='col'),a[1],a[2]); z=caps.compute_rooted(list(R),list(C),m,n,e,root,[(int(f[0]=='col'),f[1],f[2])])
            if z is None: continue
            lst=caps.pack(*z)
            try: lean=not caps.check(list(R),list(C),m,n,e,lst,root,[])
            except Exception: lean=False
            if not lean: continue
            T=nm[a][2]; rq=bounds.table(m,n,e); rt=[list(x) for x in zip(*rq)]; o=caps.oriented([(q[0],q[1],tuple(q[2]),q[3]) for q in lst],a[0])
            cn=build(list(R),list(C),a[1],T,rq,blk=True,caps=o) if a[0]=='row' else build(list(C),list(R),a[1],T,rt,blk=True,caps=o)
            new=dict(rest); new[f]=('0'*64,'b',10**6); new[a]=(hashlib.sha256(dimacs(*cn).encode()).hexdigest(),'br',10**6+1)
            U._rc.clear(); U._rc[R,C,a]=dict(caps=lst,upto=10**6+1); r=U.chk(arg(new)); print('  A =',a,'\n  F =',f,'(hash 000..., never refuted)\n  audit says:',r[2:]); done=1; break
        if done: break
    if done: break
