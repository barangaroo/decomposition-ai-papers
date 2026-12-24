"""Extra: refute sampled roots with an OWN completion CNF: no enc.cpp, no type constraints, only the free columns sorted (one symmetric group), no use of other roots.
Used: ball of the root (Lemma 2), >=76 edges, girth, and facts read from the configuration list with D empty (own enumeration agrees): column sizes 2..4,
row type in the live list with D empty => 4<=p(v)<=6, row degree 2..5.  Plain solver verdicts, no checked proofs."""
import pickle,json,random,itertools,subprocess,sys,time; from ref_u import *; from sv import BIN,W
from pysat.card import CardEnc,EncType
Z=pickle.load(open('cell.pkl','rb')); ty,cf,mem=Z['ty'],Z['cf'],Z['mem']; m,n=23,32; L0=json.load(open('live_after.json'))['0']
S0={q[0] for f in L0 for q in cf[f][1]}; p=lambda t:sum(x-1 for x in ty[t]); P0={p(cf[f][0]) for f in L0}; D0={len(ty[cf[f][0]]) for f in L0}; print('facts',S0,P0,D0,flush=True)
def cnf(i):
    t,ch,sl=cf[i]; E=set(); r=1; c=0; todo=[]; row_p={0:p(t)}; row_d={0:len(ty[t])}; col_d={}
    for q in ch:
        g=list(mem[q]); g.remove(t); E.add((0,c)); col_d[c]=q[0]; 
        for u in g: E.add((r,c)); o=list(ty[u]); o.remove(q[0]); row_p[r]=p(u); row_d[r]=len(ty[u]); todo.append((r,o)); r+=1
        c+=1
    r2=r
    for a,o in todo:
        for k in o:
            E.add((a,c)); col_d[c]=k
            for _ in range(k-1): E.add((r,c)); r+=1
            c+=1
    assert r+sl==m and c<=n; top=0; cl=[]; x={}
    def new():
        nonlocal top; top+=1; return top
    for a in range(m):
        for j in range(n):
            x[a,j]=new()
            if (a,j) in E: cl.append([x[a,j]])
            elif a<r2 or j<c: cl.append([-x[a,j]])
    def card(l,k,ge):
        nonlocal top
        if (ge and k<=0) or (not ge and k>=len(l)): return
        q=(CardEnc.atleast if ge else CardEnc.atmost)(l,k,top_id=top,encoding=EncType.seqcounter if len(l)*k<700 else EncType.totalizer); top=max(top,q.nv); cl.extend(q.clauses)
    for a in range(m):
        l=[x[a,j] for j in range(n)]; card(l,row_d.get(a,min(D0)),True); card(l,row_d.get(a,max(D0)),False)
    for j in range(n):
        l=[x[a,j] for a in range(m)]; card(l,col_d.get(j,min(S0)),True); card(l,col_d.get(j,max(S0)),False)
    card([x[a,j] for a in range(r2,m) for j in range(c,n)],76-len(E),True)
    pp={}; w={}
    for a,b in itertools.combinations(range(m),2):
        y=new(); pp[a,b]=pp[b,a]=y; l=[]
        for j in range(n):
            z=new(); w[a,b,j]=z; l.append(z); cl.extend([[-z,x[a,j]],[-z,x[b,j]],[z,-x[a,j],-x[b,j]],[-z,y]])
        cl.append([-y]+l); cl.extend([-u,-v] for u,v in itertools.combinations(l,2))
    for a in range(m):
        l=[pp[a,b] for b in range(m) if b!=a]; card(l,row_p.get(a,min(P0)),True); card(l,row_p.get(a,max(P0)),False)
    for (a,b,j),z in w.items():
        for d in range(m):
            if d not in(a,b): cl.append([-z,-pp[a,d],-pp[b,d],x[d,j]])
    for q in itertools.combinations(range(m),4):
        for a,b,c_,d in((q[0],q[1],q[2],q[3]),(q[0],q[1],q[3],q[2]),(q[0],q[2],q[1],q[3])):
            b_=[-pp[a,b],-pp[b,c_],-pp[c_,d],-pp[d,a]]; cl.append(b_+[pp[a,c_]]); cl.append(b_+[pp[b,d]])
    for j in range(c,n-1):                       # free columns lexicographically non-increasing
        e=None
        for a in range(r2,m):
            g=[] if e is None else [-e]; cl.append(g+[x[a,j],-x[a,j+1]]); v=new(); cl.append(g+[v,x[a,j],x[a,j+1]]); cl.append(g+[v,-x[a,j],-x[a,j+1]]); e=v
    return top,cl
R=json.load(open(GA+'/combo_23_32/roots_840.json'))['sat']; random.seed(5); res={}
for k in sorted(random.sample(range(840),300),key=lambda k:R[k]['seconds'])[:int(sys.argv[1])]:
    top,cl=cnf(R[k]['config']); f=W+'o.cnf'; open(f,'w').write('p cnf %d %d\n'%(top,len(cl))+''.join(' '.join(map(str,c+[0]))+'\n' for c in cl)); t=time.time()
    rc=subprocess.run([BIN+'cadical','-q','-n','-t',sys.argv[2],f],capture_output=True).returncode; v={10:'SAT',20:'UNSAT'}.get(rc,'timeout'); res[v]=res.get(v,0)+1
    print(k,R[k]['config'],'after',R[k]['after'],v,'%.1f'%(time.time()-t),'theirs',R[k]['seconds'],flush=True)
print(res,'DONE')
