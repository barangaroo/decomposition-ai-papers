import json,sys,os
D=sys.argv[1]
def find(o):
    if isinstance(o,dict):
        for k,v in o.items():
            if k.lower() in('adjacencylist','adjacencymatrix'): return k,v
            r=find(v)
            if r: return r
    if isinstance(o,list) and len(o)<50:
        for v in o:
            r=find(v)
            if r: return r
for i in (51036,57796,57797,57798):
    o=json.load(open(f'{D}/{i}.json')); k,v=find(o); 
    if 'list' in k.lower(): E={(min(a,b),max(a,b)) for a,l in enumerate(v) for b in l}; n=len(v)
    else: n=len(v); E={(a,b) for a in range(n) for b in range(a+1,n) if v[a][b] in(1,True)}
    open(f'{D}/{i}.txt','w').write(f'{n} {len(E)}\n'+'\n'.join('%d %d'%e for e in sorted(E))+'\n'); print(i,k,n,len(E))
