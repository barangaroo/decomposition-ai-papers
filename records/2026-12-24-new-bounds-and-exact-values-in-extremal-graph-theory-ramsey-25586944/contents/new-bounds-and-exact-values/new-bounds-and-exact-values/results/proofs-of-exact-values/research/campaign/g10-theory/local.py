"""Local-structure prover for ex(m,n;{C4,C6,C8}). All lemma numbers refer to README.md.
A 'cell problem' is: rows m, columns n, exactly e edges, girth >= 10; U = proved upper bounds on strictly smaller cells."""
import itertools, os, subprocess, hashlib, time, threading, tempfile, select, shutil
import numpy as np, highspy, scipy.sparse as sp
HERE=os.path.dirname(os.path.abspath(__file__)); BIN=os.path.join(HERE,'../../f42-work/bin')
INF=highspy.kHighsInf; BIG=10**6
class TooBig(Exception): pass
def conv(A,B):
    R={}
    for (a,b),x in A.items():
        for (c,d),y in B.items():
            k=(a+c,b+d);z=x+y
            if z<R.get(k,BIG): R[k]=z
    return R
def mn(A,B):
    R=dict(A)
    for k,v in B.items():
        if v<R.get(k,BIG): R[k]=v
    return R
class Cell:
    """row types ty[i]=(d, degrees of its columns, S=sum(deg-1)); column types g[k]=array of k row-type ids; cf = row configurations"""
    def __init__(s,m,n,e,U,lim_cols=1.5e6,lim_cfg=3e5):
        s.m,s.n,s.e,s.U,s.lim=m,n,e,U,lim_cfg; s._nd={}; s._rb={}; s.cf=[]; s.g={}; s.ty=[]
        dr=s.nd(1,0); dc=s.nd(0,1)
        if dr<1 or dc<1: raise TooBig('isolated vertices not excluded')   # the lists below assume every degree >= 1
        if dr>e//m or dc>e//n: return
        if dr*dc==1: raise TooBig('min degrees 1,1')
        # Lemma 2 with minimum degrees: possible column / row degrees
        s.ks=[k for k in range(dc,m+1) if k+k*(dr-1)*(dc-1)<=m and 1+k*(dr-1)*(1+(dc-1)*(dr-1))<=n]
        s.ds=[d for d in range(dr,n+1) if d+d*(dc-1)*(dr-1)<=n and 1+d*(dc-1)*(1+(dr-1)*(dc-1))<=m]
        ty=[]
        for d in s.ds:
            for c in s.msets(d,(m-1)//(1+(dr-1)*(dc-1))):
                S=sum(c)-d
                if 1+S+S*(dr-1)*(dc-1)>m or d+S*(dr-1)>n: continue           # Lemma 2
                if d+c[0]-1<s.nd(1,1) or sum(c)<s.nd(1,d) : continue          # Lemma 1
                if d>=2 and d+c[0]+c[1]-2<s.nd(1,2): continue
                ty.append((d,c,S))
        while True:                                                          # Lemma 2, iterated
            ms={k:min([t[2] for t in ty if k in t[1]],default=BIG) for k in s.ks}
            md={k:min([t[0] for t in ty if k in t[1]],default=BIG) for k in s.ks}
            t2=[t for t in ty if 1+t[2]+sum((k-1)*(ms[k]-(k-1)) for k in t[1])<=m and t[0]+sum((k-1)*(md[k]-1) for k in t[1])<=n]
            if len(t2)==len(ty): break
            ty=t2
        s.ty=ty
        if not ty: return
        s.S=np.array([t[2] for t in ty]); s.D=np.array([t[0] for t in ty]); Q=np.array([sum(t[1]) for t in ty])
        for k in s.ks:
            idx=np.array([i for i,t in enumerate(ty) if k in t[1]],dtype=np.int64)
            if len(idx)==0: continue
            g=s.gen(idx,k,lim_cols)
            T=(s.D[g]-1).sum(1)
            g=g[1+T+((Q[g]-k)-(s.D[g]-1)).sum(1)*(dr-1)<=n]                   # Lemma 2
            s.g[k]=np.array([r for r in g if s.okcol(k,r)],dtype=np.int64).reshape(-1,k)   # Lemma 1
        s.configs()
    def nd(s,r,c):
        """edges that must touch a set of r rows and c columns (Lemma 1)"""
        if (r,c) not in s._nd:
            assert (r,c)!=(0,0)
            a,b=s.m-r,s.n-c; s._nd[r,c]=s.e-(s.U[a,b] if a>0 and b>0 else 0)
        return s._nd[r,c]
    def msets(s,d,Smax,lo=0):
        if d==0: yield (); return
        for k in s.ks:
            if k<lo: continue
            if d*(k-1)>Smax: break
            for r in s.msets(d-1,Smax-(k-1),k): yield (k,)+r
    def gen(s,idx,k,lim):
        """k-multisets of idx with k+sum(S_u-(k-1))<=m and 1+sum(d_u-1)<=n (Lemma 2, rows/columns near a column)"""
        assert len(idx)<2**15
        a=s.S[idx]-(k-1);d=s.D[idx]-1;o=np.arange(len(idx));am=a.min();dm=d.min()
        G=o[:,None].astype(np.int16);sa=a.copy();sd=d.copy()
        for j in range(1,k):
            L=[];la=[];ld=[];tot=0
            for x in o:
                q=np.nonzero((G[:,-1]<=x)&(sa+a[x]+(k-1-j)*am<=s.m-k)&(sd+d[x]+(k-1-j)*dm<=s.n-1))[0]
                L.append(np.hstack([G[q],np.full((len(q),1),x,np.int16)]));la.append(sa[q]+a[x]);ld.append(sd[q]+d[x]);tot+=len(q)
                if tot>lim: raise TooBig('column types')
            G=np.vstack(L);sa=np.concatenate(la);sd=np.concatenate(ld)
        return idx[G[(sa<=s.m-k)&(sd<=s.n-1)].astype(np.int64)]
    def chk(s,D): return all(v>=s.nd(r,c) for (r,c),v in D.items() if (r,c)!=(0,0) and r<=s.m and c<=s.n)
    def rb(s,t,k):
        """row of type t hanging from a column of degree k: min touched edges over subsets of {row, its other columns},
        as dict (rows,cols)->cost, for (column not chosen, column chosen: edge to it already counted)"""
        if (t,k) not in s._rb:
            d,c,_=s.ty[t];o=list(c);o.remove(k);out={};inn={};pre=0
            for j in range(len(o)+1):
                if j: pre+=o[j-1]
                out=mn(out,{(0,j):pre,(1,j):d+pre-j}); inn=mn(inn,{(0,j):pre,(1,j):d-1+pre-j})
            s._rb[t,k]=(out,inn)
        return s._rb[t,k]
    def okcol(s,k,g):
        A={(0,0):0};B={(0,1):k}
        for t in g:
            o,i=s.rb(int(t),k);A=conv(A,o);B=conv(B,i)
        return s.chk(A) and s.chk(B)
    def configs(s):
        """row configurations (type, sorted tuple of (k, index of column type), slack = m-|ball|) passing Lemmas 1 and 2"""
        cont={}
        for k,g in s.g.items():
            for j,row in enumerate(g):
                for t in sorted(set(map(int,row))): cont.setdefault((t,k),[]).append(j)
        def branch(t,k,j):
            g=list(map(int,s.g[k][j]));g.remove(t);A={(0,0):0};B={(0,1):k}
            for u in g:
                o,i=s.rb(u,k);A=conv(A,o);B=conv(B,i)
            return mn(A,B),mn(A,{a:b-1 for a,b in B.items()}),sum(int(s.S[u])-(k-1) for u in g)
        for t,(d,slots,S) in enumerate(s.ty):
            if any((t,k) not in cont for k in slots): continue
            br={(k,j):branch(t,k,j) for k in set(slots) for j in cont[t,k]}
            ml={k:min(br[k,j][2] for j in cont[t,k]) for k in set(slots)}
            rem=[0]*(d+1)
            for i in range(d-1,-1,-1): rem[i]=rem[i+1]+ml[slots[i]]
            K=s.m-1-S
            def rec(i,last,load,ch):
                if i==d:
                    O={(0,0):0};I={(1,0):d}
                    for x in ch: O=conv(O,br[x][0]);I=conv(I,br[x][1])
                    if s.chk(O) and s.chk(I): s.cf.append((t,tuple(ch),K-load))
                    if len(s.cf)>s.lim: raise TooBig('configs')
                    return
                k=slots[i];st=last if i and slots[i-1]==k else -1
                for j in cont[t,k]:
                    if j>=st and load+br[k,j][2]+rem[i+1]<=K: rec(i+1,j,load+br[k,j][2],ch+[(k,j)])
            rec(0,-1,0,[])
    def members(s,q): return list(map(int,s.g[q[0]][q[1]]))
    def live(s,dead):
        """greatest set of non-refuted configurations closed under support (Lemma 3)"""
        L=[i for i in range(len(s.cf)) if i not in dead]
        while True:
            have={(s.cf[i][0],q) for i in L for q in s.cf[i][1]};ok={}
            for i in L:
                for q in s.cf[i][1]:
                    if q not in ok: ok[q]=all((t,q) in have for t in set(s.members(q)))
            M=[i for i in L if all(ok[q] for q in s.cf[i][1])]
            if len(M)==len(L): return L
            L=M
    def lp(s,L,cost):
        """min cost over the configuration LP (Lemma 3). Infeasible -> ('inf', integer Farkas certificate); else ('feas', support)"""
        if not L: return 'inf','no live configuration'
        qs=sorted({q for i in L for q in s.cf[i][1]});rid={};r=3
        for q in qs:
            for t in sorted(set(s.members(q))): rid[t,q]=r;r+=1
        R=[];C=[];V=[];c=0
        for i in L:
            t,ch,_=s.cf[i];R.append(0);C.append(c);V.append(1)
            for q in ch:R.append(rid[t,q]);C.append(c);V.append(1)
            c+=1
        for q in qs:
            R+=[1,2];C+=[c,c];V+=[1,q[0]];g=s.members(q)
            for t in set(g):R.append(rid[t,q]);C.append(c);V.append(-g.count(t))
            c+=1
        M=sp.csc_matrix((np.array(V,float),(R,C)),shape=(r,c)); b=np.zeros(r);b[:3]=s.m,s.n,s.e
        def solve(M,cost,b):
            c=M.shape[1];P=highspy.HighsLp();P.num_col_=c;P.num_row_=r;P.col_cost_=np.array(cost,float);P.col_lower_=np.zeros(c);P.col_upper_=np.full(c,INF)
            P.row_lower_=b;P.row_upper_=b;P.a_matrix_.format_=highspy.MatrixFormat.kColwise;P.a_matrix_.start_=M.indptr;P.a_matrix_.index_=M.indices;P.a_matrix_.value_=M.data
            h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.passModel(P);h.run();return h
        h=solve(M,[cost(i) for i in L]+[0]*len(qs),b)
        if h.getModelStatus()==highspy.HighsModelStatus.kOptimal:
            x=h.getSolution().col_value; return 'feas',[i for k,i in enumerate(L) if x[k]>1e-7]
        # phase 1 with elastic columns gives a bounded dual; round it to integers and verify exactly
        E=sp.identity(r,format='csc');h=solve(sp.csc_matrix(sp.hstack([M,E,-E])),[0]*c+[1]*(2*r),b)
        y=np.array(h.getSolution().row_dual)
        Mi=sp.csc_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(r,c)); cnt=np.array([1]*len(L)+[0]*len(qs))
        for sc in (1,2,3,4,6,12,60,10**3,10**5,10**7):
            z=np.rint(y*sc).astype(np.int64)
            v=Mi.T@z; z[0]-=max(0,int(v[:len(L)].max())); z[1]-=max(0,int(v[len(L):].max()))
            v=Mi.T@z
            if v.max()<=0 and int(z[0])*s.m+int(z[1])*s.n+int(z[2])*s.e>0:
                return 'inf',{'alpha':int(z[0]),'beta':int(z[1]),'gamma':int(z[2]),'delta':[[t,q[0],q[1],int(z[k])] for (t,q),k in rid.items() if z[k]]}
        return 'numeric',None
    def spec(s,i,L):
        """text input for enc for root configuration i, given live configurations L.
        Vertex order: rows = root, distance-2 rows, distance-4 rows (contiguous by parent), far rows; columns = root's, distance-3 (by parent), rest."""
        t,ch,sl=s.cf[i];m,n=s.m,s.n;rb=[-1]*m;cb=[-1]*n;cols=[];rows2=[];nr=1;grp=[]
        for (k,j) in ch:
            g=s.members((k,j));g.remove(t);cols.append({0});a=len(rows2)
            for u in g:
                o=list(s.ty[u][1]);o.remove(k);cols[-1].add(nr);rows2.append((nr,u,o));nr+=1
            grp.append((a,len(rows2)))
        c3=[]
        for r,u,o in rows2:
            for q in o: c3.append((len(cols),q,r));cols.append({r})
        kn=nr;blk=0;span={}
        for c,q,r in c3:
            a=nr
            for _ in range(q-1): cols[c].add(nr);rb[nr]=blk;nr+=1
            blk+=1;span['c',c]=(a,nr);span['r',r]=(span.get(('r',r),(a,0))[0],nr)
        assert nr+sl==m and len(cols)<=n
        for r in range(nr,m): rb[r]=blk
        for c in range(len(cols),n): cb[c]=0
        for x,(a,b) in enumerate(grp):
            w=[span['r',rows2[y][0]] for y in range(a,b) if ('r',rows2[y][0]) in span]
            if w: span['b',x]=(w[0][0],w[-1][1])
        pairs=[]
        def pr(x,y):
            if x in span and y in span:
                (a,b),(c,d)=span[x],span[y];assert b-a==d-c and b==c
                if b>a: pairs.append((a,c,b-a))
        for x in range(len(c3)-1):
            if c3[x][1:]==c3[x+1][1:]: pr(('c',c3[x][0]),('c',c3[x+1][0]))
        for a,b in grp:
            for y in range(a,b-1):
                if rows2[y][1]==rows2[y+1][1]: pr(('r',rows2[y][0]),('r',rows2[y+1][0]))
        for x in range(len(ch)-1):
            if ch[x]==ch[x+1]: pr(('b',x),('b',x+1))
        ids=sorted({s.cf[x][0] for x in L});pos={u:x for x,u in enumerate(ids)};ks,bad=s.forbidden(L,pos)
        ft=[-1]*m;fd=[-1]*n;ft[0]=pos[t]
        for r,u,_ in rows2: ft[r]=pos[u]
        for x,(k,_) in enumerate(ch): fd[x]=ks.index(k)
        for c,q,_ in c3: fd[c]=ks.index(q)
        J=lambda x:' '.join(map(str,x))
        M=[''.join('?' if c>=len(cols) and r>=kn else '1' if c<len(cols) and r in cols[c] else '0' for c in range(n)) for r in range(m)]
        out=[f'{m} {n} {s.e}']+M+[J(x) for x in([s.ds[0]]*m,[s.ds[-1]]*m,[s.ks[0]]*n,[s.ks[-1]]*n,rb,cb)]
        out+=[f'{len(ks)} {J(ks)}',str(len(ids))]+[J(s.ty[u][1].count(k) for k in ks) for u in ids]+[J(ft),J(fd),str(len(bad))]
        # composition of the distance-3 columns, from the live configurations of the distance-2 rows
        by=s.by_type(L);sec=[];forb=[];x=0;par=[y for y,(a,b) in enumerate(grp) for _ in range(a,b)]
        for y,(r,u,o) in enumerate(rows2):
            cs=[c for c,q,w in c3 if w==r]; q1=ch[par[y]]
            if not cs: continue
            tup=set()
            for f in by[u]:
                f=list(s.cf[f][1])
                if q1 in f:
                    f.remove(q1); 
                    G=[[q for q in f if q[0]==k] for k in sorted(set(o))]
                    for w in itertools.product(*[set(itertools.permutations(g)) for g in G]): tup.add(sum(w,()))
            ch3=[sorted({w[z] for w in tup}) for z in range(len(cs))]
            for z,c in enumerate(cs): sec.append(f'{c} {len(ch3[z])} '+' '.join(f'{q[0]} '+J(pos[t] for t in s.members(q)) for q in ch3[z]))
            for z in range(len(cs)):
                for z2 in range(z+1,len(cs)):
                    ok={(w[z],w[z2]) for w in tup}
                    forb+=[f'{cs[z]} {i1} {cs[z2]} {i2}' for i1,a in enumerate(ch3[z]) for i2,b in enumerate(ch3[z2]) if (a,b) not in ok]
        out+=[f'{k} {len(b)} {J(b)}' for k,b in bad]+[str(len(sec))]+sec+[str(len(forb))]+forb+[str(len(pairs))]+[J(x) for x in pairs]
        return '\n'.join(out)+'\n'
    def by_type(s,L):
        d={}
        for i in L: d.setdefault(s.cf[i][0],[]).append(i)
        return d
    def forbidden(s,L,pos):
        """minimal multisets (size<=3) of live row types that lie in no live column type of degree k"""
        lc={}
        for q in {q for i in L for q in s.cf[i][1]}: lc.setdefault(q[0],[]).append(sorted(pos[u] for u in s.members(q)))
        ks=sorted(lc);bad=[]
        for a,k in enumerate(ks):
            sub={z:set() for z in(1,2,3)}
            for g in lc[k]:
                for z in(1,2,3): sub[z]|=set(itertools.combinations(g,z))
            for z in range(1,min(3,k)+1):
                for b in itertools.combinations_with_replacement(range(len(pos)),z):
                    if b not in sub[z] and (z==1 or all(c in sub[z-1] for c in itertools.combinations(b,z-1))): bad.append((a,b))
        return ks,bad
def encode(spec): return subprocess.run([os.path.join(HERE,'enc')],input=spec.encode(),capture_output=True,check=True).stdout
def certify(spec,tl,work,tag='',heap=2500,grace=600):
    """cadical --lrat | sha256 | cake_lpr, all streamed. Accepts only: solver rc 20, checker rc 0 and the exact verdict line.
    Never hangs: both FIFO opens are polled against process exit, and a watchdog kills both processes after 2*tl+grace seconds.
    cnf_sha is the hash of the file on disk that the checker read (hashed after the check)."""
    d=tempfile.mkdtemp(prefix='g10_',dir=work);f=os.path.join(d,'x.cnf');f1,f2=os.path.join(d,'q'),os.path.join(d,'p')
    t0=time.time();ck=cd=None;rfd=w=None
    try:
        with open(f,'wb') as o: o.write(encode(spec))
        os.mkfifo(f1);os.mkfifo(f2);out=open(os.path.join(d,'out'),'w+b')
        rfd=os.open(f1,os.O_RDONLY|os.O_NONBLOCK)                      # reader exists before the solver starts
        ck=subprocess.Popen([os.path.join(BIN,'cake_lpr'),f'--CML_HEAP_SIZE={heap}',f,f2],stdout=out,stderr=subprocess.STDOUT)
        cd=subprocess.Popen([os.path.join(BIN,'cadical'),'-q','--unsat','--lrat','--binary=false','-t',str(tl),f,f1],stdout=subprocess.DEVNULL)
        dog=threading.Timer(2*tl+grace,lambda:(cd.kill(),ck.kill()));dog.daemon=True;dog.start()
        while w is None and ck.poll() is None:
            try: w=os.open(f2,os.O_WRONLY|os.O_NONBLOCK);os.set_blocking(w,True)
            except OSError: time.sleep(0.005)
        h=hashlib.sha256();nb=0
        while True:
            ended=cd.poll() is not None                                # tested before the read, so nothing written earlier is missed
            try: b=os.read(rfd,1<<20)
            except BlockingIOError: select.select([rfd],[],[],0.5);continue
            if not b:
                if ended: break
                time.sleep(0.002);continue
            h.update(b);nb+=len(b)
            if w is not None:
                try:
                    v=memoryview(b)
                    while v: v=v[os.write(w,v):]
                except BrokenPipeError: os.close(w);w=None
        if w is not None: os.close(w);w=None
        crc=ck.wait();dog.cancel();out.seek(0);txt=out.read().decode(errors='replace');out.close()
        ok=cd.returncode==20 and crc==0 and 's VERIFIED UNSAT' in txt.splitlines()
        with open(f,'rb') as o: sha=hashlib.sha256(o.read()).hexdigest()
        return dict(rc=cd.returncode,verdict='s VERIFIED UNSAT' if ok else f'not verified (checker rc {crc}): {txt.strip()[-80:]}',cnf_sha=sha,proof_sha=h.hexdigest(),proof_bytes=nb,seconds=round(time.time()-t0,2))
    finally:
        for p in(cd,ck):
            if p and p.poll() is None: p.kill();p.wait()
        for x in(rfd,w):
            if x is not None: os.close(x)
        shutil.rmtree(d,ignore_errors=True)
