"""own coverage check: every branching below START must have all values z = 0..cols[j]-1 of one column j; leaves = verified cases"""
import sys,json,os,pickle; T='/tmp/claude-0/s/367171328974/scratchpad/re/g10-theory/research/campaign/g10-theory'; sys.path.insert(0,T); import local,split
refs=json.load(open('current.json'))['sat']; c=pickle.load(open('cell.pkl','rb')); L=c.live({r['config'] for r in refs}); SPEC=c.spec(38002,L); _,_,cols,fb=split.sections(SPEC); print('columns with their number of values',cols)
R=[json.loads(l) for l in open(sys.argv[1])]; assert all(r['rc']==20 and r['verdict']=='s VERIFIED UNSAT' for r in R); leaf={tuple(map(tuple,r['choices'])) for r in R}
def full(p):
    if p in leaf: return 1
    nx={x[len(p)][0] for x in leaf if x[:len(p)]==p and len(x)>len(p)}
    if len(nx)!=1: return 0
    j=nx.pop(); s=[full(p+((j,z),)) for z in range(cols[j])]; return sum(s) if all(s) else 0
base=((5,0),(9,0),(3,2))
for k in range(cols[4]): 
    n=sum(x[:4]==base+((4,k),) for x in leaf); f=full(base+((4,k),)); print('[4,%d]'%k,n,'cases','COMPLETE' if f and f==n else 'open')
