#!/usr/bin/env python3
"""starprove.py DIR m n e JOBS : own prover.  For every degree pair of the own list (lpcheck.degree_pairs) an integer certificate from the star LP (rows cnt, lab, three, two as in lpcheck.star_check), else from the neighbourhood LP
without SAT types (maxroot.farkas).  Writes DIR/pairfar_m_n_e.jsonl and DIR/left_m_n_e.json (pairs without certificate).  Nothing is believed here: lpcheck2.py DIR m n e checks the file afterwards."""
import os,sys
A9=sys.argv[:]; HERE=os.path.dirname(os.path.abspath(__file__)); sys.argv=['maxroot.py',*A9[1:5],'0','0']; exec(open(HERE+'/maxroot.py').read().split("\nif __name__=='__main__':")[0])
def star(r,c):
    N=(Counter(r),Counter(c)); sz=(m,n); row={}; I=[];J=[];X=[]; nm=[]
    for side in (0,1):
        for d in N[side]:
            for T in stars(d,N[1-side],side):
                tc=Counter(T); a=Counter({('cnt',side,d):1}); S=sum(k-1 for k in T)
                for k,q in tc.items(): a['lab',((d,k) if side==0 else (k,d))]+=q if side==0 else -q; a['three',side,k]+=q*S
                for x,z in itertools.combinations_with_replacement(sorted(tc),2):
                    p=tc[x]*(tc[x]-1)//2 if x==z else tc[x]*tc[z]
                    if p: a['two',side,x,z]+=p
                for k,v in a.items(): I.append(row.setdefault(k,len(row))); J.append(len(nm)); X.append(v)
                nm.append((side,d))
    for s in (0,1):
        for d in N[s]: row.setdefault(('cnt',s,d),len(row))
    ks=list(row); A=sp.csr_matrix((np.array(X,dtype=np.int64),(I,J)),shape=(len(ks),len(nm))); h=[]
    for k in ks:
        if k[0]=='cnt': h.append(N[k[1]][k[2]])
        elif k[0]=='lab': h.append(0)
        elif k[0]=='three': h.append(N[1-k[1]][k[2]]*(sz[k[1]]+k[2]*(k[2]-2)))
        else: O=N[1-k[1]]; a,b=k[2:]; h.append(O[a]*(O[a]-1)//2 if a==b else O[a]*O[b])
    res=linprog(np.array(h,float),A_ub=-A.T.tocsr(),b_ub=np.zeros(len(nm)),bounds=[(0 if k[0] in('two','three') else -1,1) for k in ks],method='highs')
    if res.status!=0 or res.fun>-1e-7: return None
    for mu in (60,1000,10**5,10**7):
        y=[int(round(x*mu)) for x in res.x]; val=A.T@np.array(y,dtype=np.int64); low={}
        for q,v in zip(nm,val): low[q]=min(low.get(q,0),int(v))
        for (s,d),v in low.items(): y[row['cnt',s,d]]-=v
        if sum(a*b for a,b in zip(y,h))<0: return [[list(k),v] for k,v in zip(ks,y) if v]
def go(p):
    r,c=p; y=star(r,c)
    if y and star_check(r,c,json.loads(json.dumps(y)))=='ok': return p,y,'star'
    names,row,A,rhs=table(r,c); A=A.tocsc(); z=farkas(row,A,[rhs(k) for k in row],list(range(len(names))))
    return p,(None if z is None else [[list(k),v] for k,v in zip(row,z) if v]),'nbhd'
if __name__=='__main__':
    P=degree_pairs(); print(t,'pairs',len(P),flush=True); st=Counter(); left=[]
    with ProcessPoolExecutor(int(A9[5])) as ex,open(f'{D}/pairfar_{t}.jsonl','w') as f:
        for i,(p,y,k) in enumerate(ex.map(go,P,chunksize=16)):
            if y is None: left.append(p); st['left']+=1
            else: f.write(json.dumps([*p,y,k])+'\n'); st[k]+=1
            if i%2000==1999: print(i+1,dict(st),flush=True)
    json.dump(left,open(f'{D}/left_{t}.json','w')); print('done',dict(st)); [print('LEFT',sorted(Counter(r).items()),sorted(Counter(c).items())) for r,c in left[:20]]
