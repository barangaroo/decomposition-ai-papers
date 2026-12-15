"""ESTIMATE helper: quantise a density law into n equal-mass atoms (bin means), report root alpha."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from optimize_discrete import root, CAV
k=int(sys.argv[1]); a,b,c1,c2=map(float,sys.argv[2:6]); n=int(sys.argv[6]); T=int(sys.argv[7])
G=200000
xs=[(i+0.5)/G for i in range(G)]
w=[x**(a-1)*(1-x)**b*(1+c1*x+c2*x*x) for x in xs]
s=sum(w); w=[v/s for v in w]
atoms=[];cum=0;num=0;den=0;tgt=1/n
for x,v in zip(xs,w):
    num+=x*v;den+=v
    if den>=tgt*(1-1e-12) and len(atoms)<n-1:
        atoms.append(num/den);num=0;den=0
atoms.append(num/den)
law=[(round(r*1000)/1000,1/n) for r in atoms]
print(json.dumps({"k":k,"n":n,"T":T,"law":law,"alpha_est":root(law,k,T,CAV[k])}))
