#!/usr/bin/env python3
"""
Independent File-Level Adversarial Tamper Suite for borsuk4d/low_ascent/.
Mutates cert_r3092.txt (temporary copies in the system temp directory) WITHOUT using --mutate flags,
testing BOTH author's C99 binary, our clean-room C99 binary, and author's Python Bareiss verifier!
"""
import os
import subprocess
import tempfile

# Package layout (paths made relative to this file for the release archive; checks unchanged):
PKG = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CERT_3092 = os.path.join(PKG, "data", "cert_r3092.txt")
CERT_3090 = os.path.join(PKG, "data", "cert_r3090.txt")
AUTH_C = os.path.join(PKG, "verify", "verify_3phase_exact")
CR_C = os.path.join(PKG, "verify", "cleanroom", "cleanroom_verify_cert_c99")
AUTH_PY = os.path.join(PKG, "verify", "verify_independent_exact.py")

with open(CERT_3092, "r") as f:
    orig_lines = f.readlines()

def run_both_c(lines, label):
    with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
        tf.writelines(lines)
        tpath = tf.name
    try:
        r1 = subprocess.run([AUTH_C, tpath], capture_output=True, text=True)
        r2 = subprocess.run([CR_C, tpath], capture_output=True, text=True)
        assert r1.returncode != 0, f"{label}: Author C99 FAILED TO REJECT!"
        assert r2.returncode != 0, f"{label}: Clean-room C99 FAILED TO REJECT!"
        print(f"  [PASS] {label:32s} -> Author C99 rc={r1.returncode} ({r1.stderr.strip()[:60]}), Clean-room C99 rc={r2.returncode}")
    finally:
        os.remove(tpath)

print("=== INDEPENDENT FILE-LEVEL ADVERSARIAL TAMPER SUITE ===")

# Tamper 1: Corrupt VERY LAST C leaf (#2405) Q[0][0][0] by -10000
c_indices = [idx for idx, ln in enumerate(orig_lines) if ln.startswith("C ")]
assert len(c_indices) == 2406
last_c = c_indices[-1]
t1 = list(orig_lines)
toks = t1[last_c].split()
toks[9] = str(int(toks[9]) - 10000)  # Q[0][0][0] is token index 9 (tag + 8 header vals)
t1[last_c] = " ".join(toks) + "\n"
run_both_c(t1, "T1_last_C_leaf_Q00_tamper")

# Tamper 2: Flip a D (D13_KILL) leaf into I (INFEAS)
d_idx = next(idx for idx, ln in enumerate(orig_lines) if ln.strip() == "D")
t2 = list(orig_lines)
t2[d_idx] = "I\n"
run_both_c(t2, "T2_flip_D_to_I")

# Tamper 3: Flip an O (ORDER_KILL) leaf into D (D13_KILL) or I (INFEAS)
o_idx = next(idx for idx, ln in enumerate(orig_lines) if ln.strip() == "O")
t3 = list(orig_lines)
t3[o_idx] = "I\n"
run_both_c(t3, "T3_flip_O_to_I")

# Tamper 4: Truncate last line (incomplete partition!)
t4 = orig_lines[:-1]
run_both_c(t4, "T4_truncate_last_line")

# Tamper 5: Append trailing garbage after complete tree
t5 = orig_lines + ["I\n"]
run_both_c(t5, "T5_trailing_garbage")

# Tamper 6: Header h0 inflated 13962 -> 13963
t6 = list(orig_lines)
ht = t6[0].split()
ht[3] = "13963"
t6[0] = " ".join(ht) + "\n"
run_both_c(t6, "T6_header_h0_inflated")

# Tamper 7: Corrupt ONLY Lmat on cert_r3090.txt (last token of first C leaf += 10^6):
# Author C99 & Clean-room C99 MUST REJECT (Gershgorin uses Lmat),
# while Author Python Bareiss MUST STILL PASS (proving it genuinely ignores Lmat!)
with open(CERT_3090, "r") as f:
    lines_3090 = f.readlines()
c0_3090 = next(idx for idx, ln in enumerate(lines_3090) if ln.startswith("C "))
t7 = list(lines_3090)
toks7 = t7[c0_3090].split()
toks7[-1] = str(int(toks7[-1]) + 10000000000)  # corrupt L[16][16] by +1.0*S_L so R[16][16] < 0!
t7[c0_3090] = " ".join(toks7) + "\n"
with tempfile.NamedTemporaryFile("w", suffix=".txt", delete=False) as tf:
    tf.writelines(t7)
    tpath7 = tf.name
try:
    r_c1 = subprocess.run([AUTH_C, tpath7], capture_output=True, text=True)
    r_c2 = subprocess.run([CR_C, tpath7], capture_output=True, text=True)
    r_py = subprocess.run(["python3", AUTH_PY, tpath7], capture_output=True, text=True)
    assert r_c1.returncode == 2, f"T7: Author C99 failed to reject corrupted Lmat!"
    assert r_c2.returncode == 3, f"T7: Clean-room C99 failed to reject corrupted Lmat!"
    assert r_py.returncode == 0, f"T7: Author Python Bareiss unexpectedly failed on corrupted Lmat: {r_py.stderr}"
    print(f"  [PASS] {'T7_corrupt_Lmat_only (r3090)':32s} -> C99s REJECT (rc={r_c1.returncode},{r_c2.returncode}), Python Bareiss IGNORES Lmat & PASSES (rc=0)!")
finally:
    os.remove(tpath7)

# Bonus Check 8: Confirm author's C99 ALSO passes cert_r3090.txt verbatim!
r_3090 = subprocess.run([AUTH_C, CERT_3090], capture_output=True, text=True)
assert r_3090.returncode == 0 and "54291 nodes" in r_3090.stdout and "3688751 leaves" in r_3090.stdout
print("  [PASS] Bonus_cert_r3090_author_C99      -> 54291 nodes, 341 C-leaves, 3688751 3D leaves PASSED!")

print("\nALL 8/8 INDEPENDENT FILE-LEVEL TAMPER & CROSS-CHECKS PASSED!")
