# every bound cited in the old ledger's deps.csv is itself a ledger row (or one derivation from one) with smaller m+n; list what our cells rest on transitively
import csv,re,recount as R,os
D={}
for r in csv.DictReader(open(os.path.join(R.L,"certify","deps.csv"))):
    k=(int(r["m"]),int(r["n"])); L=[]
    for p in r["dependencies"].split(";"):
        for a,b,v,rest in re.findall(r"ex\((\d+),(\d+)\)<=(\d+) (\[[^\]]*\]?)",p):
            a,b,v=int(a),int(b),int(v); q=(min(a,b),max(a,b))
            if "derived" in rest:
                c,d,w=map(int,re.search(r"ex\((\d+),(\d+)\)<=(\d+)",rest).groups()); c,d=min(c,d),max(c,d); assert R.LED[c,d][0]==w; z=q[1] if c==q[0] else q[0]
                assert max(e for e in range(999) if e-e//z<=w)==v,(k,q); q=(c,d)
            else: assert R.LED[q][0]==v,(k,q,v)
            assert sum(q)<sum(k); L.append(q)
    D[k]=L
print("ledger rows",len(R.LED),"rows with deps",len(D),"missing deps line",sorted(set(R.LED)-set(D)))
import sys
for m,n,E,x in ((18,23,54,{}),(19,24,57,{(18,23):53})):
    _,U=R.analyse(m,n,E,x); S=[q for q in U.used if q in R.LED]+([(11,17)] if m==19 else []); seen=set()
    while S:
        q=S.pop()
        if q in seen: continue
        seen.add(q); S+=D[q]
    print(m,n,"rests on",len(seen),"ledger rows; contains own cells:",(18,23) in seen or (19,24) in seen)
