import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from psi_est import psi
k=int(sys.argv[1]); T=int(sys.argv[2]); law=json.loads(sys.argv[3]); alphas=map(float,sys.argv[4].split(','))
for a in alphas: print(k,T,a,psi(law,k,a,T),flush=True)
