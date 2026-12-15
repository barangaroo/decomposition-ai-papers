"""Independent exact (Fraction) check of every exact-Q / exact-Z rank decomposition
used by rows 12, 18, 23.  Standard library only.  Reads the project's integer tensors
(their identity with the true CG tensor is checked separately in v2_e3nn_identity.py)."""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import json, sys
from fractions import Fraction as F
SO = _os.path.join(_DATA, "discovery")
CH = _os.path.join(_DATA, "chem")

def load_T(path):
    d = json.load(open(path))
    dims = d["dims"] if isinstance(d["dims"], list) else json.loads(d["dims"])
    ent = d["entries"] if isinstance(d["entries"], list) else json.loads(d["entries"])
    T = {}
    for i, j, k, v in ent:
        T[(int(i), int(j), int(k))] = F(v)
    return [int(x) for x in dims], T

def check(dims, T, terms, name):
    d0, d1, d2 = dims
    S = {}
    for a, b, c in terms:
        assert len(a) == d0 and len(b) == d1 and len(c) == d2
        for i in range(d0):
            if a[i] == 0: continue
            for j in range(d1):
                if b[j] == 0: continue
                ab = a[i] * b[j]
                for k in range(d2):
                    if c[k] == 0: continue
                    S[(i, j, k)] = S.get((i, j, k), 0) + ab * c[k]
    keys = set(S) | set(T)
    bad = [x for x in keys if S.get(x, 0) != T.get(x, 0)]
    ok = not bad
    print(f"{name:40s} dims={dims} R={len(terms):3d}  exact match: {ok}" + ("" if ok else f"  ({len(bad)} bad entries)"))
    return ok

allok = True
# exact-Q Theorem-4 schemes (stretched channels)
for sub, tdir in (("exact_q", "tensors"), ("colab_fp64/exact_q", "colab_fp64/tensors")):
    import os
    for fn in sorted(os.listdir(f"{SO}/{sub}")):
        e = json.load(open(f"{SO}/{sub}/{fn}"))
        l1, l2, l3 = int(e["l1"]), int(e["l2"]), int(e["l3"])
        dims, T = load_T(f"{SO}/{tdir}/cg_{l1}_{l2}_{l3}.json")
        den = int(e["C_den"])
        terms = [([F(int(x)) for x in A], [F(int(x)) for x in B], [F(int(x), den) for x in C])
                 for A, B, C in zip(e["A_int"], e["B_int"], e["C_num"])]
        assert len(terms) == int(e["rank"])
        allok &= check(dims, T, terms, f"{sub}/{fn}")
# exact-Z schemes from chem_so3_cg
for sch, tens in (("cg_1_1_1_ztM2_R5.json", "cg_1_1_1.json"), ("cg_1_2_2_opt_Z_R8.json", "cg_1_2_2_opt.json"),
                  ("cg_1_1_2_ztM2_R6.json", "cg_1_1_2.json")):
    e = json.load(open(f"{CH}/schemes/{sch}"))
    dims, T = load_T(f"{CH}/tensors/{tens}")
    terms = [([F(x) for x in t["a"]], [F(x) for x in t["b"]], [F(x) for x in t["c"]]) for t in e["terms"]]
    allok &= check(dims, T, terms, f"chem/{sch} vs {tens}")
print("ALL EXACT CHECKS PASS" if allok else "SOME EXACT CHECK FAILED")
