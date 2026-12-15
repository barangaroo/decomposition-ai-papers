#!/usr/bin/env python3
"""Stability certificate for the representation matrices of the Macbeath verifier (see rep_stability_macbeath.py)."""
import os, sys, time, json, subprocess, importlib.util
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rep_stability_macbeath as RS
spec = importlib.util.spec_from_file_location("vm", os.path.join(HERE, "verify_macbeath_local_max.py"))
vm = importlib.util.module_from_spec(spec); spec.loader.exec_module(vm)
OMEGA = Fraction(1, 10**13)

def main():
    t0 = time.time()
    mp.iv.dps = 35
    geom = vm.build_macbeath_geom_iv()
    reps = vm.build_exact_reps_iv(geom, widen=False)
    gens_el = (vm.R1_G2, vm.R2_G2, vm.R3_G2)
    src = os.path.join(HERE, "certify_macbeath_core.c"); binp = os.path.join(HERE, "certify_macbeath_core")
    if not os.path.exists(binp) or os.path.getmtime(src) > os.path.getmtime(binp):
        subprocess.check_call(["clang", "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", src, "-o", binp])
    dump = json.loads(subprocess.check_output([binp, "--dump-gens"], text=True))
    sc = mp.mpf(2) ** int(dump["shift"])
    def cmat(name, d):
        flat = dump[name]
        return [[mp.iv.mpf([mp.mpf(int(flat[i*d+j][0])) / sc, mp.mpf(int(flat[i*d+j][1])) / sc]) for j in range(d)] for i in range(d)]
    cmp_ = {"7_1-": cmat("R3_71m", 7), "9_1+": cmat("R3_91p", 9), "9_2+": cmat("R3_92p", 9), "9_3+": cmat("R3_93p", 9)}
    print("=== Representation stability certificate (Macbeath's surface, PSL_2(F_8) x C_2) ===")
    for nm in vm.BASE_REPS:
        RS.certify(nm, list(reps[nm]), [None] * 1008, vm.g2_mul, gens_el, vm.ID_G2, dihedral=7,
                   extra_compare={vm.R3_G2: cmp_[nm]}, omega=OMEGA)
    RS.check_sign_character("9_2-, 9_3- (orientation)", (-1, -1, -1), gens_el, vm.g2_mul, vm.ID_G2, 1008)
    print(f"REPRESENTATION STABILITY CERTIFIED: every base generator interval widened by omega = 1e-13 "
          f"encloses an exact orthogonal representation ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
