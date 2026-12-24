import json,sys
from collections import Counter
S='/tmp/claude-0/s/905588967860/scratchpad/'
LB={k:v[0] for k,v in json.load(open(S+'lb.json')).items()}; UB=json.load(open(S+(sys.argv[1] if len(sys.argv)>1 else 'ub1.json')))
g={tuple(map(int,k.split(','))):UB[k]-LB[k] for k in UB}
print(Counter(g.values()))
N=max(b for a,b in g)
print('  ',' '.join('%2d'%n for n in range(12,N+1)))
for m in range(12,N+1): print(m,' '.join('%2s'%('' if n<m else (g[m,n] or '.')) for n in range(12,N+1)))
