"""Are the 20 named g10-theory cells alone enough to give the same bounds on every subcell of 23x32?"""
import json; from ref_u import *
N=[(18,23),(19,24),(19,28),(20,20),(20,22),(20,28),(20,30),(21,21),(21,25),(21,27),(21,31),(21,32),(22,22),(22,27),(22,29),(22,31),(23,24),(23,26),(23,29),(23,31)]
P=[tuple(x) for x in json.load(open(GA+'/combo_23_32/roots_840.json'))['key'][1]]; A,B=ubounds(known(P),24,33),ubounds(known(N),24,33)
s=[(a,b) for a in range(1,24) for b in range(1,33) if (a,b)!=(23,32)]; print(len(N),'cells give the same table on all subcells:',all(A[x]==B[x] for x in s),[(x,A[x],B[x]) for x in s if A[x]!=B[x]])
