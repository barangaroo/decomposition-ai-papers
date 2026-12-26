#!/usr/bin/env python3
"""capcheck.py DIR m n e : own exact check of class caps (caps_*.jsonl) and root caps (rcaps_*.jsonl), with my own type lists and LP rows (lpcheck2.table).
Cap (side,d,T,M,mu,y): with N >= 0 the type counts, y.A_v >= mu on the class, >= 0 on every other possible type, y >= 0 on inequality rows, y.h < mu(M+1)  =>  #class <= M.
Root cap: a vertex of type r exists, so N - e_r >= 0 solves the system with h - A_r; the same argument bounds the class among the OTHER vertices by M - [r in class].
Types refuted by EARLIER ledger rows of the same pair may be left out; 'earlier' = position < upto <= position of the row that uses the cap."""
import os,sys
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lpcheck2.py')).read().split("\nif __name__=='__main__':")[0]; exec(src)
def rows_of(p):
    q=f'{D}/{p}_{t}.jsonl'; return [json.loads(l) for l in open(q)] if os.path.exists(q) else []
def caps_ok(r,c,lst,root=None,dead=()):
    """(verdict, set of dead types the certificates really lean on)"""
    names,row,A,rhs=table(r,c); pos={q:i for i,q in enumerate(names)}; At=A.T.tocsr(); big=int(abs(A).sum(0).max()); lean=set(); N=(Counter(r),Counter(c))
    if root is not None and root not in pos: return 'root type impossible by my own rules',lean
    cls=defaultdict(list)
    for i,(s,d,f) in enumerate(names): cls[int(s=='col'),d,tuple(sorted(int(x.split(':')[0]) for x in f.split()))].append(i)
    for s,d,T,M,mu,y in lst:
        y={tp(k):v for k,v in y}
        if type(mu) is not int or mu<=0 or type(M) is not int or any(type(v) is not int for v in y.values()): return 'not integers',lean
        if any(v<0 for k,v in y.items() if k[0] in('two','three')): return 'negative multiplier',lean
        assert max(map(abs,y.values()),default=0)*big<2**61
        Y=np.zeros(len(row),dtype=np.int64)
        for k,v in y.items():
            if k in row: Y[row[k]]=v
        I=cls[s,d,tuple(T)]; val=At@Y; tot=sum(v*rhs(k) for k,v in y.items()); M1=M
        if root is not None: tot-=int(val[pos[root]]); M1-=pos[root] in I
        if M1<0 or tot>=mu*(M1+1): return 'total too large',lean
        low=val.copy(); low[I]-=mu; b=[names[i] for i in np.nonzero(low<0)[0]]
        if root in b: return 'fails on the root type itself',lean
        if set(b)-set(dead): return 'type without cover: %s'%(sorted(set(b)-set(dead))[0],),lean
        lean|=set(b)
    return 'ok',lean
def main():
    L=[(i,int(x['pair']),(x['side'],int(x['D']),x['type']),x['opt'] or '',x['verdict']) for i,x in enumerate(csv.DictReader(open(f'{D}/ad_{t}.csv')))]
    out={}; NEED=[]
    for z in rows_of('caps'):
        v,_=caps_ok(tuple(z['R']),tuple(z['C']),z['caps']); out[z['pair']]=v; print('class caps, pair',z['pair'],len(z['caps']),v,flush=True)
    ex=lambda d:tuple(k for k in sorted(d) for _ in range(d[k])); import ast
    RC={i:tuple(ex(ast.literal_eval(q.split('}')[0].strip()+'}')) for q in l.split('|')) for i,l in enumerate(open(f'{D}/pairs_{t}.txt'))}
    R={}
    for z in rows_of('rcaps'):
        q=(z['side'],z['D'],z['type']); at=min((i for i,p,y,o,v in L if p==z['pair'] and y==q and v=='s VERIFIED UNSAT'),default=None)
        if at is None: print('root caps',z['pair'],q,'no ledger row'); continue
        dead={y for i,p,y,o,v in L if p==z['pair'] and i<z['upto'] and v=='s VERIFIED UNSAT'}
        v,lean=caps_ok(*RC[z['pair']],z['caps'],q,dead) if z['upto']<=at else ('uses later rows',set())
        if 'needs' in z and {tuple(x) for x in z['needs']}!=lean: print('NEEDS FIELD DIFFERS',z['pair'],q)
        NEED.append([z['pair'],q,at,z['upto'],sorted(lean)]); R[z['pair'],q]=v; print('root caps, pair',z['pair'],q,'ledger row',at,'upto',z['upto'],'caps',len(z['caps']),v,'; earlier types available',len(dead),', leaned on',len(lean),flush=True)
    json.dump(NEED,open(f'used_caps_{t}.json','w'))
    for i,p,q,o,v in L:
        if 'r' in o and R.get((p,q))!='ok' or 'k' in o and 'r' not in o and out.get(p)!='ok': print('LEDGER ROW WITHOUT ACCEPTED CAPS',i,p,q)
if __name__=='__main__': main()
