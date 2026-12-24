"""set comparison of shapes.py cases with ref_enum.py for many parameter sets, and ledger check"""
import sys, csv, collections
sys.path.insert(0,'/home/user/decomposition.ai/research/campaign/g8-m26-29'); sys.dont_write_bytecode=True
import shapes, ref_enum as R
P=[(26,26,88,0,0),(26,27,90,0,0),(27,27,92,0,0),(26,29,94,0,1),(26,30,96,0,0),(28,28,97,0,0),(28,29,99,0,0),(28,30,101,0,0),(29,31,106,0,0),(26,32,101,0,0),(28,32,106,0,0),(29,32,108,0,0)]
for M in (14,15,17,19,21,22):
    for N in (15,16,18,20,23):
        for r2 in (0,1):
            for c2 in (0,1):
                lo=max(3*M-r2,3*N-c2)
                for E in (lo,lo+1,lo+4): P.append((M,N,E,r2,c2))
bad=0
for p in P:
    a=[shapes.show(s)+' '+''.join(map(str,q)) for s,q in shapes.cases(*p)]
    b=[R.show(c)[0]+' '+R.show(c)[1].strip('-') for c in R.cases(*p)]
    ok=len(a)==len(set(a)) and len(b)==len(set(b)) and set(a)==set(b); bad+=not ok
    if p in P[:12] or not ok: print(p,len(a),len(b),'same' if ok else 'DIFF %s %s'%(sorted(set(a)-set(b))[:3],sorted(set(b)-set(a))[:3]),flush=True)
print(len(P),'parameter sets,',bad,'differ')
