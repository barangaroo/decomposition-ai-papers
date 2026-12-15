import sys
sys.path.insert(0,'.')
from lb_tables import bounds, ORDERS
kf,rv=ORDERS['colex_asc']
ZT2=[3,7,15,33,68,141,297,601,1230,2544]
print("Table 2 row k=3 (A_{2,n}=W_3^{boxtimes n}): n | Zuiddam Prop7 | NEW (a,b,c) | gain | gain/(3*2^n - Zuiddam) | gain/2^n")
for n in range(1,int(sys.argv[1])+1):
    best,z,za=bounds(2,n,kf,rv)
    print(f"  n={n} | {z} | {best[0]} {best[1]} | +{best[0]-z} | {100*(best[0]-z)/(3*2**n-z):.2f}% | {100*(best[0]-z)/2**n:.2f}%",flush=True)
