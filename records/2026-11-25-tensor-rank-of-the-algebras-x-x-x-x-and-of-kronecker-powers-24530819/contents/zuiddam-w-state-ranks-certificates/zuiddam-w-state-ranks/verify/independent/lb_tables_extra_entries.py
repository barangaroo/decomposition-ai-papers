import sys, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lb_tables as L
kf, rv = L.ORDERS['colex_asc']
todo = [(6,2),(6,3),(5,5),(6,4),(5,6),(6,5),(6,6)]
for n,d in todo:
    t=time.time(); best,z,za = L.bounds(d,n,kf,rv)
    print(f"n={n} d={d} new={best[0]} at {best[1]} prop7={z} blaser_asym={za} [{time.time()-t:.0f}s]", flush=True)
