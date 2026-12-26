"""subvtest.py AUDIT DIR m n e PAIR SEED COUNT : cnfS (text of subv.py) on random girth-8 graphs, degrees 2 to 4 or one row of degree 5; the root is ANY row, the split uses a random non-empty choice of groups.  No deletion bounds.  UNSAT is an error."""
import sys,os,random; P0=os.path.dirname(os.path.abspath(__file__)); SEED,CNT=map(int,sys.argv[7:9]); sys.argv=sys.argv[:7]+['x']
exec(open(P0+'/subv.py').read().split("\nif __name__=='__main__':")[0]); from pysat.solvers import Cadical153; rnd=random.Random(SEED); st=Counter()
src=open(P0+'/livegen_s.py').read(); i=src.index('def typ('); exec(src[i:src.index('\n\n',i)] if 'def typ(' in src else '')
while st['graphs']<CNT:
    M_,N_=rnd.randint(14,22),rnd.randint(14,22); Ad=[set() for _ in range(M_)]; B=[set() for _ in range(N_)]; P=[(i,j) for i in range(M_) for j in range(N_)]; rnd.shuffle(P); P.sort(key=lambda p:p[0]!=0)
    for i,j in P:
        r3={x for y in Ad[i] for x in B[y]}|{i}; r5={x for a in r3 for y in Ad[a] for x in B[y]}|r3
        if any(x in r5 for x in B[j]) or len(Ad[i])>=(5 if i==0 else 4) or len(B[j])>=4: continue
        Ad[i].add(j); B[j].add(i)
    ch=True; rows=set(range(M_)); cols_=set(range(N_))
    while ch:
        ch=False
        for i in list(rows):
            if len(Ad[i]&cols_)<2: rows.discard(i); ch=True
        for j in list(cols_):
            if len(B[j]&rows)<2: cols_.discard(j); ch=True
    if len(rows)<8: st['skipped']+=1; continue
    rl,cl=sorted(rows),sorted(cols_); G=[[int(j in Ad[i]) for j in cl] for i in rl]; tr,tc=typ(G); m,n=len(rl),len(cl)
    R=sorted(map(sum,G)); C=sorted(sum(q) for q in zip(*G)); e=sum(R); U=lambda a,b:a*b; ME=lambda a,b:0
    rt=rnd.randrange(m); v=('row',fm(tr[rt])); T=pt(v[1]); size={}; Mt={('row',fm(q)) for q in tr}|{('col',fm(q)) for q in tc}
    for q in rnd.choices(tr+tc,k=20):                                                  # false types
        s='row' if q in tr else 'col'; q=list(q); a=rnd.randrange(len(q)); k=q[a][0]; q[a]=(k,tuple(sorted(rnd.choices([2,3,4],k=k-1)))); Mt.add((s,fm(tuple(sorted(q)))))
    nb=[tc[j] for j in range(n) if G[rt][j]]; el=lambda f:(len(f),tuple(sorted(d for d,_ in f)))
    GR=','.join(map(str,sorted(rnd.sample(range(len(groups(v))),rnd.randint(1,len(groups(v)))))))
    c=[]
    for g_ in chosen(v): k,q=T[g_[0]]; c.append(tuple(sorted(f for f in nb if el(f)==(k,tuple(sorted(q+(len(T),)))))))
    assert [len(x) for x in c]==[len(x) for x in chosen(v)]; assert all(set(x)<=set(near(v,Mt,g_[0])) for x,g_ in zip(c,chosen(v)))
    F,X=cnfS(v,set(Mt),c); st['graphs']+=1
    with Cadical153(bootstrap_with=[list(q) for q in F.cl]) as s: ok=s.solve_limited(expect_interrupt=False) if False else s.solve()
    st['satisfiable' if ok else 'ERROR UNSAT']+=1; st['root degree %d'%len(T)]+=1; st['groups with 2+ different types']+=any(len(set(x))>1 for x in c)
print(dict(st))
