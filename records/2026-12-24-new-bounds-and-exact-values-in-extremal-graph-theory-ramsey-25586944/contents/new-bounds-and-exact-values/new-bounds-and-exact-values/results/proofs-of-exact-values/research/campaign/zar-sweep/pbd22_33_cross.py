"""Cross-check with the general encoder sattype.encode (which found the other designs): its lex clauses are switched off, the 11 triples are imposed as units,
and rows of T stay unordered.  usage: cross.py tl procs"""
import json,sys,inspect
from multiprocessing import Pool
import sattype as Q
from pbd22_33_sat import S
src=inspect.getsource(Q.encode).replace("if rows[i]==rows[i+1]:","if rows[i]==rows[i+1] and i>=11:").replace("if cols[j]==cols[j+1]:","if False:"); ns=dict(vars(Q)); exec(src,ns)
def go(x):
    i,T,tl=x; rows=[(5,3)]*11+[(7,0)]*11          # column sizes (4,3); S first
    cols=[(1,3)]*11+[(2,2)]*22+[(3,0)]*11; f,a=ns['encode'](22,44,[4,3],[8,7],rows,cols)
    for j,t in enumerate(T):
        for p in range(11): f.append([a[p][33+j] if p in t else -a[p][33+j]])
    # remaining S columns are determined up to order: fix them (single points 0..10, then uncovered pairs in order)
    from itertools import combinations
    cov={frozenset(q) for t in T for q in combinations(t,2)}; E=[q for q in combinations(range(11),2) if frozenset(q) not in cov]
    for j,c in enumerate([(s,) for s in range(11)]+E):
        for p in range(11): f.append([a[p][j] if p in c else -a[p][j]])
    return i,{20:'UNSAT',10:'SAT'}.get(Q.cad(f,tl)[0],'TO')
if __name__=='__main__':
    C=json.load(open(S+'pbd/c113.json'))
    with Pool(int(sys.argv[2])) as p: R=p.map(go,[(i,T,int(sys.argv[1])) for i,T in enumerate(C)],chunksize=1)
    print(R)
