"""Certified chain. U = min(ledger-certified cells, star bound with A006856(m<=24), min-degree deletion, cells proved here).
Usage: chain.py OUTDIR [--cells=m,n;m,n] [--tl=200] [--cellmax=900] [--procs=4] [--order=greedy|lp] [--first=FILE]
--first: JSON list of root indices of the small side to try first (single cell only; affects the order, not what is accepted)
Writes OUTDIR/m_n.json per proved cell (checked by referee_check.py). Resumable: finished cells are kept,
and OUTDIR/m_n.partial holds the refutations of an unfinished cell (reused only if e, prior and the configuration counts agree)."""
import csv,json,os,sys,time
from multiprocessing import Pool
import local, joint
H=local.HERE;R=os.path.join(H,'../../results/bipartite-girth10-rect');W=os.environ.get('G10WORK','/tmp')
def table(): return {(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open(f'{R}/exact_table.csv'))}
def ledger():
    c={}
    for f in('certified_upper.csv','certify/aux_certified.csv'):
        for r in csv.DictReader(open(f'{R}/{f}')):
            if r['cake_lpr_verdict'].strip()=='s VERIFIED UNSAT': c[int(r['m']),int(r['n'])]=int(r['ex'])
    return c
F4={int(a):int(b) for a,b in(l.split() for l in open(f'{R}/../elementary-bounds/a006856.txt') if l.strip() and l[0]!='#') if int(a)<=24}
def bounds(cert,stop=None,M=33):
    """U on all a,b<=M with a+b<=stop"""
    U={}
    for N in range(2,(stop or 2*M)+1):
        for a in range(max(1,N-M),N//2+1):
            b=N-a;c=[a*b]
            for x,y in((a,b),(b,a)):
                if x in F4: c.append(y+F4[x])
                if x>1:
                    v=U[x-1,y];e=v
                    while (e+1)-(e+1)//x<=v: e+=1      # deleting a minimum-degree vertex
                    c.append(e)
            if (a,b) in cert: c.append(cert[a,b])
            U[a,b]=U[b,a]=min(c)
    return U
_P={}
def mk(a):
    m,n,e,U=a
    try:c=local.Cell(m,n,e,U)
    except local.TooBig as x:return str(x)
    L=c.live(());r=c.lp(L,lambda i:1+c.cf[i][2])
    return c,L,r
def sat(a):
    sp,tl,i=a;return i,local.certify(sp,tl,W,f'{os.getpid()}',1500)
def prove(m,n,e,U,tl,cellmax,P,log,part=None,prior=None,order='greedy',first=()):
    """tries, in order: one-sided LP on each side; then (two-sided if both enumerations finished) LP + SAT elimination.
    Root configurations are (side, index); side 0 has the m-side as rows."""
    t0=time.time();T=P.map(mk,[(m,n,e,U),(n,m,e,U)] if m<n else [(m,n,e,U)],1)
    if m==n: T=T*2
    log(f'{m},{n} e={e}: '+' | '.join(t if isinstance(t,str) else f'{t[0].m}x{t[0].n} types {len(t[0].ty)} configs {len(t[0].cf)} live {len(t[1])} lp {t[2][0]}' for t in T)+f' {time.time()-t0:.1f}s')
    base=dict(m=m,n=n,ex=e-1,e=e)
    for x,t in enumerate(T):
        if not isinstance(t,str) and t[2][0]=='inf':
            return dict(base,mode='one-sided',side=x,configs=[len(t[0].cf)],sat=[],farkas=t[2][1],final_live=[len(t[1])],seconds=round(time.time()-t0,1))
    ok=[x for x in(0,1) if not isinstance(T[x],str)]
    if not ok: return None
    cells=[None if isinstance(t,str) else t[0] for t in T]
    if len(ok)==2:
        J=joint.Joint(*cells);live=J.live;lp=J.lp;mode='two-sided'
    else:
        x0=ok[0];c0=cells[x0];mode='one-sided'
        def live(dead): L=[[],[]];L[x0]=c0.live({i for _,i in dead});return L
        def lp(L,cost):
            r=c0.lp(L[x0],lambda i:cost((x0,i)));return (r[0],[(x0,i) for i in r[1]]) if r[0]=='feas' else r
    snap=0;tlog=0;dead=set();done={};cost={};refs=[];key=[e,prior,mode,[len(c.cf) if c else None for c in cells]]
    if part and os.path.exists(part):
        z=json.load(open(part))
        if z['key']==key: refs=z['sat'];snap=len(refs);dead={(r['side'],r['config']) for r in refs};log(f'   resumed with {snap} refutations')
        if m==n: dead|={(1,i) for _,i in dead}
    f=lambda z:cost.get(z,1+cells[z[0]].cf[z[1]][2])
    L=live(dead);LS=[set(l) for l in L];r=lp(L,f);log(f'   {mode} live {[len(l) for l in L]} lp {r[0]} t={time.time()-t0:.0f}')
    # Continuous elimination. refs = refutations in order; entry 'after' = k means: its CNF used the live set left by refs[:k].
    run=set();queue=[];NP=P._processes;fresh=0
    import queue as Q
    res=Q.Queue()
    cur=[None]
    def greedy():
        """roots of the row type whose complete refutation kills most live roots per solve (order only: soundness does not depend on it)"""
        x=ok[0];c=cells[x];by={}
        for i in L[x]: by.setdefault(c.cf[i][0],[]).append(i)
        open_={t:[(x,i) for i in v if done.get((x,i),0)<tl and (x,i) not in run] for t,v in by.items()}
        full=[t for t,v in by.items() if not any(done.get((x,i),0)>=tl and (x,i) not in run for i in v)] or list(by)
        if cur[0] in full and open_[cur[0]]: return open_[cur[0]]
        best=None
        for t in full:
            if not open_[t]: continue
            M=live(dead|{(x,i) for i in by[t]}|({(1,i) for i in by[t]} if m==n else set()))
            g=(len(L[x])-len(M[x]))/len(by[t])
            if best is None or g>best[0]: best=(g,t)
        if best is None: return []
        cur[0]=best[1];log(f'   next type {c.ty[best[1]][1]}: {len(by[best[1]])} roots, kill ratio {best[0]:.1f}');return open_[best[1]]
    def refill():
        S=[(ok[0],i) for i in first if i in LS[ok[0]] and (ok[0],i) not in run and done.get((ok[0],i),0)<tl]   # roots requested by --first, then the usual order
        if S: return sorted(S,key=lambda z:done.get(z,0))
        if order=='greedy':
            S=greedy()
            if S: return sorted(S,key=lambda z:(done.get(z,0),f(z)))
        S=[z for z in r[1] if done.get(z,0)<tl]
        if m==n: S=sorted({(0,i) for _,i in S})
        S=[z for z in S if z[0]==ok[0]] or S            # small-side roots leave a smaller unknown block
        S=[z for z in S if z not in run]
        if len(S)<NP: S+=sorted(((x,i) for x in ok[:1] for i in L[x] if (x,i) not in S and (x,i) not in run and not done.get((x,i))),key=f)[:NP-len(S)]
        return sorted(S,key=lambda z:(done.get(z,0),f(z)))
    queue=refill()
    while r[0]!='inf':
        if time.time()-t0>cellmax or r[0]=='numeric': break
        while queue and len(run)<NP:
            z=queue.pop(0)
            if z in dead or z[1] not in LS[z[0]]: continue
            done[z]=min(tl,4*done[z] if done.get(z) else 10);run.add(z)
            if m==n: done[1,z[1]]=done[z]
            P.apply_async(sat,((cells[z[0]].spec(z[1],L[z[0]]),done[z],(z,snap)),),callback=res.put,error_callback=lambda x:res.put(x))
        if not run: break
        g=res.get()
        if isinstance(g,BaseException): raise g
        (z,k),q=g;run.discard(z)
        if q['verdict']=='s VERIFIED UNSAT' and q['rc']==20:
            q.pop('rc');refs.append({'side':z[0],'config':z[1],'after':k,**q});dead.add(z);fresh+=1
            if m==n: dead.add((1,z[1]))
        elif q['rc']==10:
            log(f'  *** SAT: {m},{n},{e} config {z} {cells[z[0]].cf[z[1]]}');open(f'{W}/SAT_{m}_{n}.txt','w').write(cells[z[0]].spec(z[1],L[z[0]]));break
        else:
            cost[z]=1000*done[z]
            if m==n: cost[1,z[1]]=cost[z]
            if q['rc']==20: log(f'  checker problem: {q}')
        if fresh>=8 or not queue:
            if fresh: L=live(dead);LS=[set(l) for l in L];snap=len(refs)
            if fresh and part: json.dump(dict(key=key,sat=refs),open(part+'~','w'));os.replace(part+'~',part)
            r=lp(L,f);fresh=0
            if time.time()-tlog>30 or r[0]=='inf': tlog=time.time();log(f'   dead {len(refs)} live {[len(l) for l in L]} lp {r[0]} t={time.time()-t0:.0f}')
            if r[0]=='feas': queue=refill()
    while run:                                          # let running solves end before the next cell
        g=res.get()
        if isinstance(g,BaseException): raise g
        run.discard(g[0][0])
    if r[0]!='inf': return None
    refs=refs[:snap];steps=refs
    return dict(base,mode=mode,side=None if mode=='two-sided' else x0,configs=[len(c.cf) if c else None for c in cells],sat=steps,farkas=r[1],final_live=[len(l) for l in L],seconds=round(time.time()-t0,1))
if __name__=='__main__':
    o=dict(x[2:].split('=') for x in sys.argv[2:]);D=sys.argv[1];os.makedirs(D,exist_ok=True)
    def log(s): print(time.strftime('%H:%M:%S'),s,flush=True)
    t=table();cert=ledger();LED=set(cert)
    for f in os.listdir(D):
        if f.endswith('.json'): r=json.load(open(f'{D}/{f}'));cert[r['m'],r['n']]=r['ex']
    want=[tuple(map(int,x.split(','))) for x in o['cells'].split(';')] if 'cells' in o else sorted(t,key=lambda k:(k[0]+k[1],-k[0]))
    with Pool(int(o.get('procs',4))) as P:
        for m,n in want:
            if (m,n) in cert: continue
            U=bounds(cert);ex=t[m,n];u=U[m,n]
            while u>ex:
                r=prove(m,n,u,U,int(o.get('tl',200)),float(o.get('cellmax',900)),P,log,f'{D}/{m}_{n}.partial',sorted([a,b] for a,b in cert if a+b<m+n and (a,b) not in LED),o.get('order','greedy'),json.load(open(o['first'])) if 'first' in o else ())
                if not r: break
                u-=1;U[m,n]=U[n,m]=u
                json.dump({**r,'prior':sorted([a,b] for a,b in cert if a+b<m+n and (a,b) not in LED),'complete':u==ex},open(f'{D}/{m}_{n}'+('.json' if u==ex else f'_e{u+1}.part'),'w'))
            assert u>=ex,('bound below a witness',m,n,u,ex)
            if u==ex:
                cert[m,n]=ex
                if not os.path.exists(f'{D}/{m}_{n}.json'): json.dump(dict(m=m,n=n,ex=ex,e=None,by='bounds',prior=sorted([a,b] for a,b in cert if a+b<=m+n and (a,b) not in LED and (a,b)!=(m,n)),complete=True),open(f'{D}/{m}_{n}.json','w'))
            log(f'{m},{n}: '+('PROVED' if u==ex else f'open, U={u} ex={ex}'))
