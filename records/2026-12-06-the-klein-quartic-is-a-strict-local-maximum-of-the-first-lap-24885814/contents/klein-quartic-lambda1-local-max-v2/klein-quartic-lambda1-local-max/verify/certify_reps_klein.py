#!/usr/bin/env python3
"""Stability certificate for the representation matrices of the Klein quartic verifier (see rep_stability_klein.py)."""
import os, sys, time, importlib.util
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import json, subprocess
import rep_stability_klein as RS
spec = importlib.util.spec_from_file_location("vk", os.path.join(HERE, "verify_klein_local_max.py"))
vk = importlib.util.module_from_spec(spec); spec.loader.exec_module(vk)
OMEGA = Fraction(1, 10**13)

def main():
    t0 = time.time()
    mp.iv.dps = 35
    eta1 = vk.bisect_eta_iv()
    geom = vk.build_klein_geom_iv(eta1)
    reps = vk.build_exact_reps_iv(geom, widen=False)
    gens_el = (vk.R1_G, vk.R2_G, vk.R3_G)
    ident = vk.norm_pgl(1, 0, 0, 1)
    elems = [None] * 336
    # Closed-form r3 matrices as built by the integer C certifier (before its widening), for comparison:
    src = os.path.join(HERE, "certify_klein_core.c"); binp = os.path.join(HERE, "certify_klein_core")
    if not os.path.exists(binp) or os.path.getmtime(src) > os.path.getmtime(binp):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src, "-o", binp])
    dump = json.loads(subprocess.check_output([binp, "--dump-gens"], text=True))
    sc = mp.mpf(2) ** int(dump["shift"])
    def cmat(name, d):
        flat = dump[name]
        return [[mp.iv.mpf([mp.mpf(int(flat[i*d+j][0])) / sc, mp.mpf(int(flat[i*d+j][1])) / sc]) for j in range(d)] for i in range(d)]
    c_r3 = {"8+": cmat("R3_8p", 8), "7+": cmat("R3_7p", 7), "6+": cmat("R3_6p", 6)}
    print("=== Representation stability certificate (Klein quartic, PGL_2(F_7)) ===")
    for nm in vk.BASE_REPS:
        RS.certify(nm, list(reps[nm]), elems, vk.pgl_mul, gens_el, ident, dihedral=7,
                   extra_compare={vk.R3_G: c_r3[nm]}, omega=OMEGA)
    RS.check_sign_character("6- (orientation)", (-1, -1, -1), gens_el, vk.pgl_mul, ident, 336)
    print(f"REPRESENTATION STABILITY CERTIFIED: every base generator interval widened by omega = 1e-13 "
          f"encloses an exact orthogonal representation ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
