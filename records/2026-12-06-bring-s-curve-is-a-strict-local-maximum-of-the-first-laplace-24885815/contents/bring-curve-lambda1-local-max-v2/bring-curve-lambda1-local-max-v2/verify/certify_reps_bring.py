#!/usr/bin/env python3
"""Stability certificate for the representation matrices of the Bring's curve verifier (see rep_stability_bring.py)."""
import os, sys, time, json, subprocess, importlib.util
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rep_stability_bring as RS
spec = importlib.util.spec_from_file_location("vb", os.path.join(HERE, "verify_bring_local_max.py"))
vb = importlib.util.module_from_spec(spec); spec.loader.exec_module(vb)
OMEGA = Fraction(1, 10**13)

def check_widening_links():
    """The widening is hard-wired in three places; require that each is at least OMEGA."""
    import re
    src_c = open(os.path.join(HERE, "certify_bring_core.c")).read()
    units = int(re.search(r"#define REP_WIDEN_UNITS \(\(i128\)(\d+)\)", src_c).group(1))
    assert Fraction(units, 2 ** 56) >= OMEGA, f"C REP_WIDEN_UNITS {units} * 2^-56 is below omega"
    src_p = open(os.path.join(HERE, "verify_bring_local_max.py")).read()
    e = int(re.search(r"OMEGA_REP = mp\.mpf\(10\) \*\* -(\d+)", src_p).group(1))
    assert Fraction(1, 10 ** e) >= OMEGA, f"Python OMEGA_REP 1e-{e} is below omega"
    print(f"  widening links: C {units}*2^-56 >= omega and Python 1e-{e} >= omega = 1e-13 (asserted)")


def main():
    check_widening_links()
    t0 = time.time()
    mp.iv.dps = 35
    phi1 = vb.bisect_phi_iv() if hasattr(vb, "bisect_phi_iv") else None
    geom = vb.build_bring_geom_iv(phi1)
    reps = vb.build_exact_reps_iv(geom, widen=False)
    gens_el = (vb.R1_G, vb.R2_G, vb.R3_G)
    src = os.path.join(HERE, "certify_bring_core.c"); binp = os.path.join(HERE, "certify_bring_core")
    if not os.path.exists(binp) or os.path.getmtime(src) > os.path.getmtime(binp):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src, "-o", binp])
    dump = json.loads(subprocess.check_output([binp, "--dump-gens"], text=True))
    sc = mp.mpf(2) ** int(dump["shift"])
    def cmat(name, d):
        flat = dump[name]
        return [[mp.iv.mpf([mp.mpf(int(flat[i*d+j][0])) / sc, mp.mpf(int(flat[i*d+j][1])) / sc]) for j in range(d)] for i in range(d)]
    cmp_ = {"4+": {vb.R2_G: cmat("R2_4", 4), vb.R3_G: cmat("R3_4", 4)},
            "5+": {vb.R2_G: cmat("R2_5", 5), vb.R3_G: cmat("R3_5", 5)}}
    print("=== Representation stability certificate (Bring's curve, S_5 x C_2) ===")
    for nm in vb.BASE_REPS:
        RS.certify(nm, list(reps[nm]), [None] * 240, vb.g_mul, gens_el, vb.ID_G, dihedral=5,
                   extra_compare=cmp_[nm], omega=OMEGA)
    for nm, eps in (("4-, 5- (orientation)", (-1, -1, -1)), ("5p+", (1, 1, -1))):
        RS.check_sign_character(nm, eps, gens_el, vb.g_mul, vb.ID_G, 240)
    import sympy as sp
    s = 1 / sp.sqrt(2)
    U6 = sp.Matrix([[1,0,0,0,0,0],[0,0,0,-s,0,-s],[0,0,s,0,-s,0],[0,0,-s,0,-s,0],[0,0,0,-s,0,s],[0,1,0,0,0,0]])
    assert sp.simplify(U6.T * U6 - sp.eye(6)) == sp.zeros(6), "U6 not exactly orthogonal"
    print("  [6- = U6^T(-wedge^2 4+)U6] U6 exactly orthogonal (SymPy)")
    print(f"REPRESENTATION STABILITY CERTIFIED: every base generator interval widened by omega = 1e-13 "
          f"encloses an exact orthogonal representation ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
