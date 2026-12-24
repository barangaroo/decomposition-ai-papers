from __future__ import annotations
"""Boundary checks and attempted corruptions of each chamber replay."""
if not __debug__:
    raise RuntimeError("Verification requires assertions")
from fractions import Fraction as R
from pathlib import Path
from copy import deepcopy
import hashlib
import json
import subprocess
import sys
import verify_a as a
import verify_b as b

HERE=Path(__file__).resolve().parent

def negative(f):
    try:f()
    except (AssertionError,ValueError,TypeError,ZeroDivisionError,OverflowError):return
    raise AssertionError("bad evidence survived")

def test():
    raw=(HERE/"pilot.json").read_bytes()
    table=json.loads(raw)
    ca=a.parse(raw)
    cb=b.decode(raw)
    assert len(ca)==len(cb)==107
    assert sum(q[1] for q in ca)==26
    assert all(q[0]==r[:7] and list(q[2])==r[7] for q,r in zip(ca,cb))
    assert a.check_cover(ca)[2]>0 and b.cover(cb)>0
    exact=[]
    def reject(name,fa,fb):
        negative(fa)
        negative(fb)
        exact.append(name)
    def malformed(name,data):
        reject(name,lambda:a.check_cover(a.parse(data)),lambda:b.cover(b.decode(data)))
    def change(name,i,j,v):
        t=deepcopy(table)
        t[i][j]=v
        malformed(name,json.dumps(t))
    malformed("no rows","[]")
    malformed("deleted interior band",json.dumps(table[:2]+table[3:]))
    malformed("deleted upper boundary",json.dumps(table[:-1]))
    malformed("floating token",raw.replace(b"36550000",b"36550000.0",1))
    malformed("nonfinite token",raw.replace(b"36550000",b"NaN",1))
    malformed("missing score",json.dumps([table[0][:-1]]+table[1:]))
    change("boolean parameter",2,7,True)
    change("unsupported branch",1,7,3)
    change("corrupted order",2,8,1)
    change("upper height extension",1,3,16000000)
    change("uncovered height endpoint",1,2,table[1][2]+1)
    change("depth hole",2,4,1)
    change("radius hole",3,0,table[3][0]+1)
    change("negative slope",1,10,-300000)
    change("zero slope",1,12,0)
    def bad_compare(name,i,idx,value):
        r=deepcopy(table[i])
        r[idx]=value
        data=json.dumps([r])
        reject(name,lambda:a.compare(a.parse(data)[0]),lambda:b.compare(b.decode(data)[0]))
    bad_compare("unjustified deficit",0,6,50000)
    bad_compare("understated graph deficit",-1,6,35000000)
    bad_compare("bad direct separator",-1,12,200000000)
    bad_compare("bad direct slant",0,17,200000000)
    bad_compare("bad exceptional separator",0,25,200000000)
    bad_compare("bad opposite witness",0,13,-100000000)
    bad_compare("bad width pivot",0,9,-200000000)
    # A sign change in the score of a distinguished top label is checked
    # independently of the ordinary chambers.
    f,extra=a.envelope(ca[0][0])
    g,depth=b.contacts(cb[0])
    w=ca[0][2]
    wrong=list(w[13:21]);wrong[-1]=R(2)
    args=(wrong,1,w[3],w[4],w[0])
    reject("top-label only",lambda:a.cross.certify(f,*args,extra=extra),
           lambda:b.compare_labels(g,*args,extra=[(0,0,0,-1,depth-1)]))
    # Compare the two independently expanded polar coefficient tables.
    for cell,_,_ in ca:
        z=a.polar.costs(cell[6],6)
        y=b.other.matrix_cost(cell[6])
        assert all(z[(k-1)*3+j-1]==y[k,j] for k in (1,2,3) for j in (1,2,3))
    files=("verify_a.py","verify_b.py","compare_a.py","compare_b.py","stress.py")
    for file in files:
        run=subprocess.run([sys.executable,"-B","-O",str(HERE/file)],capture_output=True)
        assert run.returncode and b"Verification requires assertions" in run.stderr
    assert len(exact)>=20
    return dict(sha256=hashlib.sha256(raw).hexdigest(),mutations_per_checker=len(exact),
                attempted=exact,optimized_refusals=len(files),exact_coefficients=9*len(ca))

if __name__=="__main__":print(json.dumps(test(),indent=2))
