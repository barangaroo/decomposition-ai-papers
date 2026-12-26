"""inputs_check.py REV ASSUMES.csv : walk g8-chain/derivation.csv (strict) at git revision REV down from the listed inputs.
Every cell reached needs an entry; every cited bound must be at least the derived one (a rule may cite a weaker value) and lie on a strictly smaller cell; nothing may rest on a table."""
import csv,sys,subprocess,io,re
from collections import Counter
rev,f=sys.argv[1:3]; txt=subprocess.run(['git','show',rev+':research/campaign/g8-chain/derivation.csv'],capture_output=True,text=True,check=True).stdout
D={(int(r['m']),int(r['n'])):r for r in csv.DictReader(io.StringIO(txt)) if r['mode']=='strict'}; inp=[(int(r['m']),int(r['n']),int(r['ex_at_most'])) for r in csv.DictReader(open(f))]
weak=[(a,b,v) for a,b,v in inp if (a,b) not in D or int(D[a,b]['bound'])>v]; seen=set(); todo=[(a,b) for a,b,_ in inp]; prob=[]; rules=Counter(); unparsed=[]
while todo:
    k=todo.pop()
    if k in seen: continue
    seen.add(k); r=D.get(k)
    if r is None:
        if k[0]>2: prob.append(('no entry',k))
        continue
    rules[r['rule']]+=1; u=r['uses'] or ''; L=re.findall(r'\((\d+);(\d+)\)<=(\d+)',u)
    if re.sub(r'\(\d+;\d+\)<=\d+','',u).strip(): unparsed.append((k,u[:80]))
    for a,b,v in L:
        q=(min(int(a),int(b)),max(int(a),int(b))); todo.append(q)
        if not(q[0]<=k[0] and q[1]<=k[1] and q!=k): prob.append(('not smaller',k,q))
        if q[0]<=2 and int(v)<(q[1] if q[0]==1 else q[1]+1): prob.append(('trivial cell cited too strong',k,q,v))      # two rows share at most one column
        if q in D and int(D[q]['bound'])>int(v): prob.append(('cites a value stronger than derived',k,q,v))
print('inputs',len(inp),'missing or weaker in the chain',weak); print('cells reached',len(seen),'problems',prob[:5],'unparsed',unparsed[:5]); print('(24,26) reached:',(24,26) in seen); print(dict(rules))
