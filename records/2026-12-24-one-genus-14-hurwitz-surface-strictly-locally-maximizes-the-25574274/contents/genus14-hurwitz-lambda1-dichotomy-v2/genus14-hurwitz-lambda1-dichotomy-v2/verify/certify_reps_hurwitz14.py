#!/usr/bin/env python3
"""Stability certificate for the representation matrices of the genus-14 verifier (see rep_stability_hurwitz14.py).
Each irreducible representation of PGL_2(F_13) (surface X^(1)) and PSL_2(F_13) (surface X^(3)) used by the
verifier is given by closed-form interval matrices; here we certify that the generator matrices, and the closed-form
Bruhat-block matrices used for the group averages and the closed-form matrices at the conjugacy-class
representatives used for the character checks, lie within 1e-12 of an exact orthogonal representation."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os, sys, time
from fractions import Fraction
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import importlib.util
import rep_stability_hurwitz14 as RS
from hurwitz14_reps import ClosedFormRepsIV, GENS_X1, GENS_X3, build_group_lists, pgl_mul, pgl_norm, is_psl
OMEGA = Fraction(1, 10**12)
PGL_NAMES = ["13+", "13-", "14_k1", "14_k2", "14_k3", "14_k4", "14_k5",
             "12_c1", "12_c2", "12_c3", "12_c4", "12_c5", "12_c6"]
PSL_NAMES = ["7_a", "7_b", "13", "14_1", "14_2", "12_1", "12_2", "12_3"]

def main():
    t0 = time.time()
    spec = importlib.util.spec_from_file_location("vh", os.path.join(HERE, "verify_hurwitz14_dichotomy.py"))
    vh = importlib.util.module_from_spec(spec); spec.loader.exec_module(vh)
    def om(nm):  # the widening that the verifier applies to this representation, as an exact rational
        return Fraction(str(mp.nstr(vh.OMEGA_BY_REP[nm], 3)))
    # Tie of the widening of the group-averaged tensors to the certificate (Lemma H of the paper, Section 3.7):
    # TENSOR_WIDEN must be at least 18.01 * (largest per-representation widening), and every per-representation
    # widening must satisfy the hypothesis omega <= 1e-6 of the lemma.  TENSOR_WIDEN = 0 fails here.
    assert max(vh.OMEGA_BY_REP.values()) <= mp.mpf("1e-6")
    assert vh.TENSOR_WIDEN >= mp.mpf("18.01") * max(vh.OMEGA_BY_REP.values()), \
        f"TENSOR_WIDEN {vh.TENSOR_WIDEN} is below 18.01*max(omega) = {mp.mpf('18.01') * max(vh.OMEGA_BY_REP.values())}"
    reps = ClosedFormRepsIV(dps=35)
    PGL, PSL = build_group_lists()
    assert len(PGL) == 2184 and len(PSL) == 1092
    ident = (1, 0, 0, 1)
    n_el = [(1, y, 0, 1) for y in range(13)]
    d_pgl = [(a, 0, 0, 1) for a in range(1, 13)]
    d_psl = [g for g in d_pgl if is_psl(g)]
    w_el = (0, 1, 12, 0)
    from hurwitz14_reps import pgl_inv
    def class_reps(Gl):
        seen = set(); out = []
        for g in Gl:
            if g in seen: continue
            cl = {pgl_mul(pgl_mul(h, g), pgl_inv(h)) for h in Gl}
            out.append(min(cl)); seen |= cl
        return out
    cls_pgl = class_reps(PGL); cls_psl = class_reps(PSL)
    assert len(cls_pgl) == 15 and len(cls_psl) == 9
    print("=== Representation stability certificate (genus 14: PGL_2(F_13) for X^(1), PSL_2(F_13) for X^(3)) ===")
    for nm in PGL_NAMES:
        gens = [reps.eval_pgl(nm, g) for g in GENS_X1]
        extra = {pgl_norm(g): reps.eval_pgl(nm, g) for g in n_el + d_pgl + [w_el] + cls_pgl}
        RS.certify(nm, gens, PGL, pgl_mul, tuple(GENS_X1), ident, dihedral=None, extra_compare=extra, omega=min(om(nm), OMEGA))
    for nm in PSL_NAMES:
        gens = [reps.eval_psl(nm, g) for g in GENS_X3]
        extra = {pgl_norm(g): reps.eval_psl(nm, g) for g in n_el + d_psl + [w_el] + cls_psl}
        RS.certify(nm + "(psl)", gens, PSL, pgl_mul, tuple(GENS_X3), ident, dihedral=None, extra_compare=extra, omega=min(om(nm), OMEGA))
    print("  [X^(3) representations d^- ] obtained from d by the sign of the C_2 factor of PSL_2(F_13) x C_2 (exact)")
    print(f"REPRESENTATION STABILITY CERTIFIED: every generator and Bruhat-block interval widened by omega = 1e-12 "
          f"encloses the corresponding matrix of an exact orthogonal representation ({time.time()-t0:.1f}s)")

if __name__ == "__main__":
    main()
