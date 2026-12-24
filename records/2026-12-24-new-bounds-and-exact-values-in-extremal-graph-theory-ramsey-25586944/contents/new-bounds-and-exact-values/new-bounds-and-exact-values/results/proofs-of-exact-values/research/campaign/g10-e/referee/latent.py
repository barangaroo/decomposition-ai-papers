"""Edge case E>m, E<=n, plus the empty-profile path."""
import sys; sys.dont_write_bytecode = True
import reftest as T
from reftest import enc2
R=[{0,1},{2,3},{4,5}]
for f in ("asis","P guard only"):
    s=open(enc2.__file__).read()
    if f!="asis": s=s.replace("enc.add([o[P - 1]] if len(o) >= P else [])","enc.add([o[P - 1]] if len(o) >= P else []) if P else None")
    d={"__file__":enc2.__file__,"__name__":"e"}; exec(compile(s,"e","exec"),d)
    C=[{a for a in range(3) if j in R[a]} for j in range(7)]
    for p in (None,{0:1,1:6}):
        try:
            M=d["build"](3,7,6,lambda a,b:a*b,profile=p); print(f,p,"SAT with x free:",T.solve(M),"with graph:",T.solve(M,T.label(R,C,M.root)))
        except Exception as e: print(f,p,"crash",type(e).__name__,e)
