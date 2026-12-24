# D=9 cubes (max blue degree 9): degrees in {8,9} (Lemma G); G_B[N(0)] isomorphic to H (9 vertices, max deg 3,
# sum_x max(0,2-deg_H(x)) <= 3); every y in M has >=1 blue nbr in N, total >= 45.
import sys, subprocess, networkx as nx
from pysat.card import CardEnc, EncType
import gen3
D=9; n=22
def base():
    e=gen3.build(n,D,degrange=(8,9),lexN=False)
    N=range(1,D+1); M=range(D+1,n)
    for y in M: e.atleast([-e.x(y,x) for x in N],1)
    e.cls+=CardEnc.atleast([-e.x(y,x) for y in M for x in N],45,vpool=e.pool,encoding=EncType.totalizer).clauses
    return e
if __name__=='__main__':
    outdir=sys.argv[1]
    gs=subprocess.run(['/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/nauty/geng','-q','-D3',str(D)],capture_output=True,text=True).stdout.split()
    keep=[]
    for s in gs:
        G=nx.from_graph6_bytes(s.encode())
        if sum(max(0,2-d) for _,d in G.degree())<=3: keep.append((s,G))
    open(outdir+'/H9.g6','w').write('\n'.join(s for s,_ in keep)+'\n')
    e=base(); body='\n'.join(' '.join(map(str,c))+' 0' for c in e.cls)+'\n'
    for k,(s,G) in enumerate(keep):
        Es={(min(a,b),max(a,b)) for a,b in G.edges()}
        units=[]
        for i in range(D):
            for j in range(i+1,D):
                units.append(-e.x(i+1,j+1) if (i,j) in Es else e.x(i+1,j+1))
        with open('%s/c9_%03d.cnf'%(outdir,k),'w') as f:
            f.write('c cube H=%s\np cnf %d %d\n'%(s,e.pool.top,len(e.cls)+len(units)))
            f.write(body); f.write(''.join('%d 0\n'%u for u in units))
    print('wrote',len(keep))
