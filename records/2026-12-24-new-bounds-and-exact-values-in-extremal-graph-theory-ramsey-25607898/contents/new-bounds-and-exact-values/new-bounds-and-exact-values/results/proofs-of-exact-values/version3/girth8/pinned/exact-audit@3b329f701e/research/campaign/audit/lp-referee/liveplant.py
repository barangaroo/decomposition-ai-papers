#!/usr/bin/env python3
"""liveplant.py MAXLIVE.py BOUNDS.csv SEED CONTROLS : real girth-8 graphs with all degrees 3 or 4 through the WHOLE CNF of step Q (maxsat.cnf2 + live types), for both encodings (g8-c's live, own forbid).
The graph itself is fixed: relabelled by own code (captest.layout) until no allowed swap makes the outer part larger, then given as assumptions.  Bounds: the rows of BOUNDS.csv below the cell (true upper bounds), so that
F.cols[j].ge(4) may be a literal or a constant as in the real runs.  Root: a vertex of largest w of its side, every type that attains it.  Must be accepted with the lists = own types, and with lists enlarged by types
of w <= w(root).  Control: one occurring type (not the root's own if on the root's side) left out: must be rejected.  Also counted: 'column has degree 4' agrees with the graph."""
import sys,os,csv,glob,random,re,itertools,tempfile
from collections import Counter
LV,BF,seed,ctl=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]); rnd=random.Random(seed); HERE=os.path.dirname(os.path.abspath(__file__)); d0=tempfile.mkdtemp(); st=Counter(); from pysat.solvers import Cadical153
sys.argv=['x','x','plant']; src=open(LV).read(); ns={'__name__':'x','__file__':LV}; sys.argv=['x',HERE,'x']; exec(src[:src.index('if PLANT:')],ns); live=ns['live']; import livetwo
lay=open(HERE+'/captest.py').read(); lay=lay[lay.index('def layout'):lay.index('def sat(')].replace('key=lambda x:-deg(x)','key=lambda x:deg(x)'); B0=list(csv.DictReader(open(BF)))
for f in sorted(glob.glob(HERE+'/../../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')):
    M,N,E=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups())
    if N>31: continue
    with open(f'{d0}/minimal_{M}_{N}.csv','w') as o:
        o.write('m,n,ex_at_most\n'); [o.write('%s,%s,%s\n'%(r['m'],r['n'],r['ex_at_most'])) for r in B0 if int(r['m'])+int(r['n'])<M+N and int(r['m'])<=M and int(r['n'])<=N]
    __file__=HERE+'/maxsat.py'; sys.argv=['maxsat.py',d0,str(M),str(N),str(E)]; exec(open(__file__).read().split("\nif __name__=='__main__':")[0]); exec(lay)
    G=acheck.matrix(acheck.g6(open(f).read()),M); assert acheck.check_matrix(G,'g8')==E; r=sorted(map(sum,G)); c=sorted(map(sum,zip(*G)))
    if set(r)|set(c)!={3,4}: continue
    Gt=[list(x) for x in zip(*G)]; ty=[livetwo.types(G),livetwo.types(Gt)]; st['graphs']+=1
    for s in (0,1):
        g=Gt if s else G; a=[{j for j,x in enumerate(q) if x} for q in g]; b=[{j for j,x in enumerate(q) if x} for q in zip(*g)]; w0=max(map(W,ty[s])); deg=lambda x:0
        for T in sorted({x for x in ty[s] if W(x)==w0}):
            v=rnd.choice([i for i,x in enumerate(ty[s]) if x==T]); Q=layout(a,b,v); lo=1+sum(len(q) for _,q in T); d=len(T); own,oth=set(ty[s]),set(ty[1-s]); pool=[x for x in livetwo.ALLT if W(x)<=w0]
            cases=[('accepted, own types',own,oth,True),('accepted, longer lists',own|set(rnd.sample(pool,min(20,len(pool)))),oth|set(rnd.sample(livetwo.ALLT,20)),True)]
            for _ in range(ctl):
                if len(own)>1: x=rnd.choice(sorted(own-{T})); cases.append(('rejected, root side',set(pool)-{x},set(livetwo.ALLT),False))
                x=rnd.choice(sorted(oth)); cases.append(('rejected, other side',set(pool),set(livetwo.ALLT)-{x},False))
            for tag,LO,LX,want in cases:
                for enc in ('live','own'):
                    F,X,dg=cnf2(r,c,s,d,T,E); four=[F.cols[j].ge(4) for j in range(len(X[0]))]; dr=[x==4 for x in dg]; st['constant ge(4)']+=sum(isinstance(x,bool) for x in four); st['literal ge(4)']+=sum(not isinstance(x,bool) for x in four)
                    if enc=='live': live(F,X,dg,four,sorted(LO),sorted(LX))
                    else: livetwo.forbid(F,X,dr,four,LO); livetwo.forbid(F,[list(z) for z in zip(*X)],four,dr,LX)
                    u=[(1 if Q[i][j] else -1)*X[lo+i][d+j] for i in range(len(Q)) for j in range(len(Q[0]))]
                    with Cadical153(bootstrap_with=[list(z) for z in F.cl]) as z:
                        k=z.solve(assumptions=u); st[enc,tag]+=k==want; st[enc,tag,'of']+=1
                        if k!=want: print('WRONG',enc,tag,(M,N,E),s,T)
                        if k:
                            mo=set(z.get_model()); cd=[sum(X[i][j] in mo for i in range(len(X))) for j in range(len(X[0]))]; st['degree 4 right']+=all((x if isinstance(x,bool) else x in mo)==(y==4) for x,y in zip(four,cd)); st['degree 4 tested']+=1
    print((M,N,E),'done',flush=True)
for k,v in st.items(): print(k,v)
