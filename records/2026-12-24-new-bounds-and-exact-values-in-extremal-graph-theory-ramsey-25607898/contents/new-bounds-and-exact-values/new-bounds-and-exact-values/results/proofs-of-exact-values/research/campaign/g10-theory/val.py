"""Soundness test at e = ex. For witness graphs from exact_table: with U = true table values (plus star/deletion bounds), every row and every column of the
graph must have its configuration on the list; the set of configurations used must stay live (one- and two-sided) with a feasible LP; and the CNF of a used
configuration, restricted to only the types the graph uses, must be satisfiable. Usage: val.py SEED SECONDS [NMAX]"""
import signal,sys,time,random,itertools,subprocess,os,tempfile
import networkx as nx
import chain,local,joint
R=chain.R
def sides(G,m):
    cs=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    for bits in itertools.product((0,1),repeat=len(cs)):
        A=set().union(*(c[b] for c,b in zip(cs,bits)))
        if len(A)==m: return A,set(G)-A
def used(c,G,A,B):
    tid={t[1]:i for i,t in enumerate(c.ty)};col={k:{tuple(sorted(map(int,r))):j for j,r in enumerate(g)} for k,g in c.g.items()}
    ty={v:tid[tuple(sorted(G.degree(x) for x in G[v]))] for v in A}
    ct={x:(G.degree(x),col[G.degree(x)][tuple(sorted(ty[v] for v in G[x]))]) for x in B}
    cid={(t,tuple(sorted(ch))):i for i,(t,ch,_) in enumerate(c.cf)}
    return [cid[ty[v],tuple(sorted(ct[x] for x in G[v]))] for v in A]
def _al(*a): raise TimeoutError
if __name__=='__main__':
    signal.signal(signal.SIGALRM,_al)
    random.seed(int(sys.argv[1]));lim=float(sys.argv[2]);NM=int(sys.argv[3]) if len(sys.argv)>3 else 99;t0=time.time();t=chain.table()
    U=chain.bounds(t);ks=[k for k in t if sum(k)<=NM];random.shuffle(ks);n1=n2=0;cells=[];skip=[]
    for m,n in ks:
        if time.time()-t0>lim: break
        e=t[m,n];G=nx.from_graph6_bytes(open(f'{R}/certs/b468_m{m}_n{n}_e{e}.g6','rb').read().strip());A,B=sides(G,m)
        V={k:v for k,v in U.items() if k not in((m,n),(n,m))}   # target cell absent: any use would raise KeyError
        signal.alarm(12)
        try:c=local.Cell(m,n,e,V);d=local.Cell(n,m,e,V);signal.alarm(0)
        except (local.TooBig,TimeoutError): signal.alarm(0);skip.append((m,n));continue
        ua,ub=used(c,G,A,B),used(d,G,B,A);J=joint.Joint(c,d)
        dead={(0,i) for i in range(len(c.cf)) if i not in set(ua)}|{(1,i) for i in range(len(d.cf)) if i not in set(ub)}
        L=J.live(dead);assert set(L[0])==set(ua) and set(L[1])==set(ub),(m,n)
        assert J.lp(L,lambda z:1)[0]=='feas' and c.lp(sorted(set(ua)),lambda z:1)[0]=='feas' and d.lp(sorted(set(ub)),lambda z:1)[0]=='feas'
        n1+=m+n
        for x,L1 in((c,L[0]),(d,L[1])):
            i=random.choice(L1)
            with tempfile.NamedTemporaryFile(suffix='.cnf') as f:
                f.write(local.encode(x.spec(i,L1)));f.flush()
                q=subprocess.run([local.BIN+'/cadical','-q','-n','-t','20',f.name],stdout=subprocess.DEVNULL).returncode
            assert q!=20,('UNSAT on a real graph',m,n,i);n2+=q==10
        cells.append((m,n))
    print(f'OK: {len(cells)} cells, {n1} root configurations found and live, {n2} planted CNFs satisfiable, skipped (too big) {skip}\ncells: {sorted(cells)}')
