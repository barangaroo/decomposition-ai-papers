import sys; sys.path.insert(0,'.')
from psi_lib import *
from fractions import Fraction as Fr
import time
law=[(Fr(1,20),Fr(1,4)),(Fr(2,5),Fr(1,2)),(Fr(17,20),Fr(1,4))]
t=time.time()
for T in [128,256,384,512]:
    psi,S,c=psi_atoms(Fr(1067,250),law,T)
    print(T, '%.10e'%float(psi), 'site',float(S[T]),'corr',float(c), round(time.time()-t,1))
