# real girth-8 graphs with all degrees 3 or 4: CNF of step Q with live lists = own types + some absent ones of w <= max must be satisfiable; without one own type of a vertex class it must reject the graph itself
import sys,os,glob,random,subprocess,tempfile,time
S=os.environ['S']; WD=S+'/aud/research/campaign/audit/lpr2'; rnd=random.Random(7); os.chdir(WD)
src=open('maxlive.py').read(); i=src.index("MODE = A[7:]"); sys.argv=['x',WD,'x']; ns={}
code=src[:i]; exec(code); LIVE=live
def cad(F,lim):
    f=tempfile.mktemp(dir=S); open(f,'w').write(F.text()); t=time.time(); r=subprocess.run([S+'/aud/research/f42-work/bin/cadical','-q','-n','-t',str(lim),f],stdout=subprocess.DEVNULL).returncode; os.remove(f); return {10:'SAT',20:'UNSAT'}.get(r,'?'),round(time.time()-t,1)
import re
for g in sorted(glob.glob(S+'/aud/research/results/bipartite-girth8-rect/certs/b46_m2[4-9]_n*.g6')):
    a,b,E=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',g).groups())
    if b>30: continue
    sys.argv=['maxtwo.py',S+'/none',str(a),str(b),str(E)]; __file__=WD+'/maxsat.py'; HERE=WD
    exec(open(WD+'/maxsat.py').read().split("\nif __name__=='__main__':")[0]); pt=lambda f:f
    M=acheck.matrix(acheck.g6(open(g).read()),a); r=sorted(map(sum,M)); c=sorted(map(sum,zip(*M)))
    if set(r)|set(c)!={3,4}: continue
    ty=typ(M); out=[]
    for s in (0,1):
        T=max(ty[s],key=lambda T:(W_(T) if False else sum(x-1 for _,q in T for x in q),T)); w0=sum(x-1 for _,q in T for x in q)
        pool=[t for d in (3,4) for t in __import__('itertools').combinations_with_replacement([(k,q) for k in (3,4) for q in __import__('itertools').combinations_with_replacement((3,4),k-1)],d) if sum(x-1 for _,q in t for x in q)<=w0]
        F,X,deg=cnf2(r,c,s,len(T),T,E); LO=sorted(set(ty[s])|set(rnd.sample(pool,3))); LX=sorted(set(ty[1-s])); LIVE(F,X,deg,[F.cols[j].ge(4) for j in range(len(X[0]))],LO,LX); out.append((s,len(LO),len(LX),cad(F,60)))
    print(a,b,E,out,flush=True)
