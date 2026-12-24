import sys,csv,json; sys.path.insert(0,'.')
import audit as U, nbhd_lp as L, bounds
from run_rooted import pairs,fmt
from collections import Counter
m,n,e=26,34,105; led=list(csv.DictReader(open('ad_26_34_105.csv'))); dead={}
for i,r in enumerate(led):
    if r['verdict']=='s VERIFIED UNSAT': dead.setdefault(int(r['pair']),{}).setdefault((r['side'],int(r['D']),r['type']),(r['cnf_sha'],r.get('opt') or '',i))
out={(int(r['pair']),r['side'],int(r['D']),r['type']) for r in csv.DictReader(open('merged_26_34_105.csv'))}
tot=mine=ext=0; k=Counter()
for d in map(json.loads,open('farkas_26_34_105.jsonl')):
    p=d['pair']; V,K,h,A=L.model(d['R'],d['C'],m,n,e); A=A.tocsc(); y={U.tup(a):b for a,b in d['y']}; Y=[y.get(q,0) for q in K]
    use={(('row','col')[v[0]],v[1],fmt(v[2])) for i,v in enumerate(V) if v[0]!='slack' and sum(Y[a]*int(b) for a,b in zip(A.indices[A.indptr[i]:A.indptr[i+1]],A.data[A.indptr[i]:A.indptr[i+1]]))<0}
    if not use: continue
    ty={(('row','col')[v[0]],v[1],fmt(v[2])):v for v in V if v[0]!='slack'}
    U.hashlib_skip=1
    todo=list(use); seen=set(todo)
    while todo:
        q=todo.pop(); sha,opt,pos=dead[p][q]; k[opt or 'none']+=1
        if 'r' in opt:
            r=U.RCAPS(m,n,e).get((tuple(d['R']),tuple(d['C']),q,sha)) or U.RCAPS(m,n,e).get((tuple(d['R']),tuple(d['C']),q,None))
            nd=r.get('needs')
            if nd is None: nd=[(('row','col')[a],b,c) for a,b,c in U.caps.check(d['R'],d['C'],m,n,e,r['caps'],(int(q[0]=='col'),q[1],q[2]),[(int(x[0]=='col'),x[1],x[2]) for x,z in dead[p].items() if z[2]<r['upto']])]
            for x in map(tuple,nd):
                if x not in seen: seen.add(x); todo.append(x)
    e2=sum((p,)+q in out for q in seen); tot+=len(seen); ext+=e2; print('pair',p,'used',len(seen),'from c4star',e2)
print('total used',tot,'from c4star',ext,dict(k))
