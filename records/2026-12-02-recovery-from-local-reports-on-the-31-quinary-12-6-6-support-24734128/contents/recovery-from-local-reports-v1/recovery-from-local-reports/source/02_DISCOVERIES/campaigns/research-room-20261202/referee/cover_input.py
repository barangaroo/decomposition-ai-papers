"""Prepare projectively normalized primal and dual certificate coordinates."""
from pathlib import Path
from itertools import product
import json
import numpy as np
root=Path(__file__).resolve().parents[4]
data=root/"02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"
P=np.array([a for a in product(range(5),repeat=6) if next((x for x in a if x),0)==1])
for item in json.loads(data.read_text())["classes"]:
    nx={}
    for side in ("G","H"):
        patterns=((P@np.array(item[side])%5)!=0)@(2**np.arange(12))
        nx[side]={int(m):a for m,a in zip(patterns,P) if bin(m).count("1")==6}
    print(item["id"],len(nx["G"]))
    for m,a in nx["G"].items():
        print(*a,*nx["H"][4095^m],4095^m)
