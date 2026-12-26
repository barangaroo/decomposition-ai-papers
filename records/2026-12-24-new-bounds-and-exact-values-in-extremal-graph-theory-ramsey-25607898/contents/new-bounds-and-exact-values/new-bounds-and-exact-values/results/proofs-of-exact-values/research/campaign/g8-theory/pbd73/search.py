"""search.py ORDER ORBITS_ON_S SECS PROCS [START STEP]: KM exact cover for every allowed T-structure of one subgroup class (nc = only non-cyclic if several)."""
import sys, os, subprocess, tempfile, time, json, itertools
from multiprocessing import Pool
from groups import *
W='/tmp/claude-0/s/367171328974/scratchpad/'; CAD='/home/user/decomposition.ai/research/f42-work/bin/cadical'
def perms(G,acts,m):
    out=[]
    for g in sorted(G):
        p=list(g); b=8
        for i,k in m:
            a=acts[i][g]
            for _ in range(k): p+=[b+x for x in a]; b+=len(a)
        out.append(p)
    return out
def check(B):
    from collections import Counter
    c=Counter(frozenset(q) for b in B for q in itertools.combinations(b,2)); return len(c)==2628 and set(c.values())=={1} and Counter(map(len,B))=={4:434,3:8}
def run(a):
    G,acts,m,tl,tag=a; P=perms(G,acts,m); d=tempfile.mkdtemp(dir=W); t=time.time()
    inp='73 %d\n'%len(P)+'\n'.join(' '.join(map(str,p)) for p in P)+'\n%d\n'%len(FORB)+'\n'.join('%d %d'%q for q in FORB)
    with open(d+'/c.cnf','w') as f: e=subprocess.run([W+'km',d+'/cols'],input=inp,stdout=f,stderr=subprocess.PIPE,text=True).stderr.split()
    if int(e[5]): r='EMPTYROW'
    else:
        o=subprocess.run([CAD,'-q','-t',str(tl),d+'/c.cnf'],capture_output=True,text=True).stdout; r='UNSAT' if 's UNSAT' in o else 'SAT' if 's SAT' in o else 'TO'
        if r=='SAT':
            M={int(x) for l in o.splitlines() if l[0]=='v' for x in l[1:].split()}; C=[tuple(map(int,l.split())) for l in open(d+'/cols')]
            B={tuple(sorted(p[i] for i in C[j-1])) for j in range(1,len(C)+1) if j in M for p in P}|set(TR); assert check(B); open('FOUND_%s_%d.json'%(tag,os.getpid()),'w').write(json.dumps(dict(structure=m,blocks=sorted(B))))
    subprocess.run(['rm','-r',d]); return m,r,e[1],e[3],round(time.time()-t,1)
if __name__=='__main__':
    o,orb,tl,pr=int(sys.argv[1]),eval(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); cyc=sys.argv[5] if len(sys.argv)>5 else 'any'
    for G in classes(subgroups(EL),EL):
        q=[];L=set(range(8))
        while L: x=min(L);y={g[x] for g in G};q.append(len(y));L-=y
        if len(G)!=o or sorted(q)!=orb: continue
        if cyc=='nc' and max(order(g) for g in G)==len(G): continue
        Hs,acts,sz,ok=gsets(G); ok.sort(key=lambda m:sum(k for _,k in m)); print('group order',o,'subgroup orders',[len(h) for h in Hs],'structures',len(ok),flush=True); cnt={}
        with Pool(pr) as p:
            for m,r,R,C,t in p.imap(run,[(G,acts,m,tl,'%d'%o) for m in ok]):
                cnt[r]=cnt.get(r,0)+1
                if r!='EMPTYROW': print([(sz[i],k) for i,k in m],r,'rows',R,'cols',C,t,'s',flush=True)
        print('TOTAL',cnt,flush=True)
