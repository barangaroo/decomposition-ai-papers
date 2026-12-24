#!/usr/bin/env python3
"""Splits one of the 119 cubes on the rows of the first two size-3 columns.
In henc.py rows of a type are lex non-increasing in B, so in every type block the rows on column 0 come first, then those on column 1 only; the first
row (a type with two 3-columns) lies on columns 0 and 1.  So the counts per block fix both columns.  Subcube = henc CNF + unit clauses for B[.][0], B[.][1].
The cover CNF (henc CNF + negation of every subcube) is refuted too, so completeness does not rest on this comment.
  sub119.py run INDEX FIRST LAST OUT.csv CADICAL CAKE WORK JOBS     (LAST = -1: all; subcube -1 is the cover; FIRST > LAST runs downwards)
  sub119.py count INDEX"""
import sys,os,csv,itertools,subprocess,time
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.dirname(D))
from concurrent.futures import ProcessPoolExecutor,as_completed
import henc
from run119 import sha,P
def subcubes(i):
    r={int(x["index"]):x for x in csv.DictReader(open(D+"/list119.csv"))}[i]; d=henc.parse(",".join(map(str,P)),r["types"])[1]; assert d[0][0][1]==2
    st=[]; k=0
    for t,c in d: st.append(k); k+=c
    bl=[(t[1],c) for t,c in d]; out=[]
    def ways(cap,tot): return [x for x in itertools.product(*[range(min(c,tot)+1) for c in cap]) if sum(x)==tot]
    for x in ways([(c-(q==0)) if b else 0 for q,(b,c) in enumerate(bl)],2):                 # other rows on column 0
        for y in ways([(c-(q==0)-x[q]) if b else 0 for q,(b,c) in enumerate(bl)],2):        # other rows on column 1, not on column 0
            c0={0}; c1={0}
            for q in range(len(bl)):
                a=st[q]+(q==0); c0|=set(range(a,a+x[q])); c1|=set(range(a+x[q],a+x[q]+y[q]))
            if [int(v in c0) for v in range(23)]>=[int(v in c1) for v in range(23)]: out.append((sorted(c0),sorted(c1)))
    return r,d,out
def job(a):
    i,s,cad,cake,work=a; r,d,L=subcubes(i); E,B,g=henc.build(23,32,P,d); lit=lambda c:[(B[v][j] if v in c[j] else -B[v][j]) for j in(0,1) for v in range(23)]
    if s>=0:
        for l in lit(L[s]): E.add([l])
    else:
        for c in L: E.add([-l for l in lit(c)])
    f=os.path.join(work,"s%d_%d_%d.cnf"%(i,s,os.getpid())); pr=f[:-4]+".lrat"; E.write(f); cs=sha(f); t=time.time()
    rc=subprocess.run([cad,"-q","--unsat","--lrat","--binary=false",f,pr],capture_output=True).returncode; dt=time.time()-t; ph,nb,v="",0,"rc=%s"%rc
    if rc==20:
        ph,nb=sha(pr),os.path.getsize(pr); k=subprocess.run([cake,"--CML_HEAP_SIZE=1500",f,pr],capture_output=True,text=True); q=k.stdout.strip().splitlines()
        v=q[-1].strip() if q and k.returncode==0 else "cake rc=%d"%k.returncode
    for q in (f,pr):
        if os.path.exists(q): os.remove(q)
    return [i,s,len(L),cs,ph,nb,v,"%.2f"%dt]
def main():
    i=int(sys.argv[2]); n=len(subcubes(i)[2])
    if sys.argv[1]=="count": print(i,n,subcubes(i)[0]["types"]); return
    a,b=int(sys.argv[3]),int(sys.argv[4]); out,cad,cake,work=sys.argv[5:9]; b=n-1 if b==-1 and a>=-1 else b
    done={(int(r[0]),int(r[1])) for r in csv.reader(open(out)) if r[6]=="s VERIFIED UNSAT"} if os.path.exists(out) else set(); I=range(a,b+1) if a<=b else range(a,b-1,-1)
    with ProcessPoolExecutor(int(sys.argv[9])) as X:
        for x in as_completed([X.submit(job,(i,s,cad,cake,work)) for s in I if (i,s) not in done]):
            r=x.result()
            with open(out,"a") as f: f.write(",".join(map(str,r))+"\n")
            print(*r[:3],r[6],r[7],flush=True)
if __name__=="__main__": main()
