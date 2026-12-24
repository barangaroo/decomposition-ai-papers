# own check: no (23,28) graph of the root type. Points 4..19 second level (mate v^1, group (v-4)//4), 20..22 outer. Variables: the 19 further lines as triples.
# split: degree-3 set LOW, then ALL lines through one outer point, both up to isomorphism (exact graph isomorphism, no lex clauses).
import itertools as I,sys,os,subprocess,tempfile,time
import networkx as nx
from networkx.algorithms.isomorphism import categorical_node_match as cnm
from pysat.card import CardEnc,EncType
from multiprocessing.pool import ThreadPool
B='/home/user/decomposition.ai/research/f42-work/bin/'; V=range(4,23); g=lambda v:(v-4)//4 if v<20 else v
NM=cnm('c',0)
def G(low,lines,o):
    H=nx.Graph(); 
    for v in V: H.add_node(v,c=('pt',v in low,v>=20,v==o))
    for a in range(4,20,2): H.add_node(('m',a),c='m'); H.add_edge(('m',a),a); H.add_edge(('m',a),a+1); H.add_node(('g',g(a)),c='g'); H.add_edge(('m',a),('g',g(a)))
    for l in lines:
        H.add_node(l,c='l'); H.add_edges_from((l,x) for x in l)
    return H
def reps(items,o=None):
    out={}
    for low,lines in items:
        H=G(low,lines,o); k=nx.weisfeiler_lehman_graph_hash(H,node_attr='c',iterations=5)
        if not any(nx.is_isomorphic(H,K,node_match=NM) for K,_ in out.get(k,[])): out.setdefault(k,[]).append((H,(low,lines)))
    return [x for L in out.values() for _,x in L]
lows=reps([(frozenset(c)|frozenset(range(20,20+3-s)),()) for s in range(4) for c in I.combinations(range(4,20),s)])
print('degree-3 placements',len(lows),flush=True)
def ok(lines):   # no triangle, no repeated pair, among second-level lines and the chosen ones
    J=set(); L=[(a,a+1) for a in range(4,20,2)]+list(lines)
    for l in L:
        for p in I.combinations(sorted(l),2):
            if p in J: return False
            J.add(p)
    for v in V: 
        pass
    adj={v:{x for p in J if v in p for x in p if x!=v} for v in V}
    for a,b in J:
        c=adj[a]&adj[b]; w=[l for l in L if a in l and b in l][0]
        if c-set(w): return False
    return True
cubes=[]
for low,_ in lows:
    o=22; d=3 if o in low else 4; cur=[(low,())]
    for i in range(d):
        nxt=[]
        for lo,ls in cur:
            used={x for l in ls for x in l}
            for a,b in I.combinations([v for v in V if v!=o and v not in used],2):
                if a<20 and b<20 and g(a)==g(b): continue
                n=tuple(sorted(ls+(tuple(sorted((a,b,o))),)))
                if ok(n): nxt.append((lo,n))
        cur=reps(nxt,o)
    cubes+=cur; print(sorted(low),'cubes',len(cur),flush=True)
print('total cubes',len(cubes),flush=True)
TR=[t for t in I.combinations(V,3) if len({g(v) for v in t})==3]
def cnf(low,lines,extra=0):
    T={t:i+1 for i,t in enumerate(TR)}; top=len(T); J={}; cl=[]
    for p in I.combinations(V,2):
        top+=1; J[p]=top; ts=[T[t] for t in TR if p[0] in t and p[1] in t]
        if p[1]<20 and p[1]==p[0]^1: cl.append([top]); assert not ts; continue
        for x in ts: cl.append([-x,top])
        cl.append([-top]+ts); cl+=[[-x,-y] for x,y in I.combinations(ts,2)]
    for t in I.combinations(V,3):                       # three pairwise joined points lie on one line
        a,b,c=t; cl.append([-J[a,b],-J[a,c],-J[b,c]]+([T[t]] if t in T else []))
    for v in V:
        r=(3 if v in low else 4)-(1 if v<20 else 0)
        c=CardEnc.equals([T[t] for t in TR if v in t],r,top_id=top,encoding=EncType.seqcounter); cl+=c.clauses; top=max(top,c.nv)
    for l in lines: cl.append([T[l]])
    return top,cl
def solve(a):
    i,(low,lines)=a; d=tempfile.mkdtemp(dir=os.environ['SCR']); top,cl=cnf(low,lines); f=d+'/a'; t=time.time()
    open(f,'w').write('p cnf %d %d\n'%(top,len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    rc=subprocess.run([B+'cadical','-q','-t','900','--lrat','--binary=false',f,f+'.l'],stdout=subprocess.DEVNULL).returncode; v=''
    if rc==20: v=subprocess.run([B+'cake_lpr','--CML_HEAP_SIZE=1500','--CML_STACK_SIZE=300',f,f+'.l'],capture_output=True,text=True).stdout.strip().split('\n')[-1]
    subprocess.run(['rm','-rf',d]); return i,rc,v,round(time.time()-t,1)
if len(sys.argv)>1: cubes=cubes[:int(sys.argv[1])]
n=0;T0=time.time()
for i,rc,v,t in ThreadPool(2).imap(solve,enumerate(cubes)):
    n+=v=='s VERIFIED UNSAT'
    if v!='s VERIFIED UNSAT': print('NOT',i,cubes[i],rc,v,flush=True)
    if i%50==0 or t>60: print(i+1,'verified',n,'last',t,'s, elapsed',round(time.time()-T0),flush=True)
print('DONE',len(cubes),'verified',n,round(time.time()-T0))
