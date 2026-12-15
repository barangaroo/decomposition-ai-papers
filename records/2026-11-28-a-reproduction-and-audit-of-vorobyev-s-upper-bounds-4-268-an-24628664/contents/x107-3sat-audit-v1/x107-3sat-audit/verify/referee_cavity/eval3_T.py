import sys; sys.path.insert(0,'.')
from psi_lib import psi_atoms
x=[0.14785260367047864, 0.6137771758726045, 0.919481969331472*0+0.9195645594159164, 0.4797654270796868, 0.3946512473136095]
law=[(x[0],x[3]),(x[1],x[4]),(x[2],1-x[3]-x[4])]
for a in sys.argv[1:]:
    psi,S,c=psi_atoms(a,law,640)
    print(a,{t:'%.6e'%(float(S[t])+float(c)) for t in (128,256,384,512,640)},flush=True)
