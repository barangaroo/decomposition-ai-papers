import sys, itertools, networkx as nx
def load(f):
    L=[l.strip() for l in open(f) if l.strip() and not l.startswith('#')]
    rows=[l for l in L if set(l)<=set('01')]
    if rows: 
        E=[(i,len(rows)+j) for i,r in enumerate(rows) for j,c in enumerate(r) if c=='1']; return len(rows),len(rows[0]),E
    E=[tuple(map(int,l.replace(',',' ').split()[:2])) for l in L if l.replace(',',' ').split()[0].lstrip('-').isdigit()]; return None,None,E
for f in sys.argv[1:]:
    m,n,E=load(f); G=nx.Graph(E)
    print(f,'rows',m,'cols',n,'vertices',G.number_of_nodes(),'edges',G.number_of_edges(),'bipartite',nx.is_bipartite(G),'girth',nx.girth(G))
