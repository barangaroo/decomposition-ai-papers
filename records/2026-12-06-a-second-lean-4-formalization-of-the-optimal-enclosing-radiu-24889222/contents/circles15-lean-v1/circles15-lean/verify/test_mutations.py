#!/usr/bin/env python3
"""
test_mutations.py — 14 adversarial tamper/mutation tests against verify/certify_c15.
Every mutated certificate MUST be rejected with a nonzero exit code!
"""
import subprocess, tempfile, os, sys

CERT_BIN = sys.argv[1]
CERT_FILE = sys.argv[2]

with open(CERT_FILE, "r") as f:
    ORIG_LINES = f.readlines()

def run_cert(lines, name):
    with tempfile.NamedTemporaryFile("w", suffix=".cert", delete=False) as tf:
        tf.writelines(lines)
        tpath = tf.name
    try:
        r = subprocess.run([CERT_BIN, tpath], capture_output=True, text=True, timeout=60)
        return r.returncode, r.stdout, r.stderr
    finally:
        os.unlink(tpath)

mutations = []

# M1: Corrupt magic header
m1 = list(ORIG_LINES); m1[0] = m1[0].replace("C15_CERT_V1", "C15_FAKE_V1")
mutations.append(("M1_bad_magic", m1))

# M2: Shrink D15_HI_G below true D15 (156332 -> 156330)
m2 = list(ORIG_LINES); toks = m2[0].split(); toks[2] = "156330"; m2[0] = " ".join(toks) + "\n"
mutations.append(("M2_shrink_D15_below_true", m2))

# M3: Widen ANAL_LO below rho5 - 1/32 (109449 -> 109447)
m3 = list(ORIG_LINES); toks = m3[0].split(); toks[6] = "109447"; m3[0] = " ".join(toks) + "\n"
mutations.append(("M3_widen_ANAL_LO", m3))

# M4: Widen ANAL_HI above rho5 + 1/32 (113544 -> 113546)
m4 = list(ORIG_LINES); toks = m4[0].split(); toks[7] = "113546"; m4[0] = " ".join(toks) + "\n"
mutations.append(("M4_widen_ANAL_HI", m4))

# M5: Drop first CASE and decrement n5 in header
c_idxs = [i for i, l in enumerate(ORIG_LINES) if l.startswith("CASE ")]
m5 = list(ORIG_LINES[:c_idxs[0]]) + list(ORIG_LINES[c_idxs[1]:])
toks = m5[0].split(); toks[8] = str(int(toks[8]) - 1); m5[0] = " ".join(toks) + "\n"
mutations.append(("M5_drop_one_comp", m5))

# M6: Duplicate CASE 0 over CASE 1
m6 = list(ORIG_LINES[:c_idxs[1]]) + list(ORIG_LINES[c_idxs[0]:c_idxs[1]]) + list(ORIG_LINES[c_idxs[2]:])
mutations.append(("M6_duplicate_comp", m6))

# M7: Corrupt first S split cut out of bounds
s_idx = next(i for i, l in enumerate(ORIG_LINES) if l.startswith("S "))
m7 = list(ORIG_LINES); st = m7[s_idx].split(); st[2] = "999999"; m7[s_idx] = " ".join(st) + "\n"
mutations.append(("M7_bad_split_cut", m7))

# M8: Corrupt a cycle edge type (change et to 0 so sum drops)
lc_idx = next(i for i, l in enumerate(ORIG_LINES) if l.startswith("L C "))
m8 = list(ORIG_LINES); ct = m8[lc_idx].split()
for k in range(4, len(ct), 2): ct[k] = "0"
m8[lc_idx] = " ".join(ct) + "\n"
mutations.append(("M8_zero_cycle_edges", m8))

# M9: Truncate a cycle (duplicate node -> non-simple)
m9 = list(ORIG_LINES); ct = m9[lc_idx].split(); ct[5] = ct[3]; m9[lc_idx] = " ".join(ct) + "\n"
mutations.append(("M9_nonsimple_cycle", m9))

# M10: Put L A on a non-(2,2,2,2,2) leaf
m10 = list(ORIG_LINES); m10[lc_idx] = "L A\n"
mutations.append(("M10_analytic_on_wrong_comp", m10))

# M11: Put L Y on a non-(2,2,2,2,2) leaf
m11 = list(ORIG_LINES); m11[lc_idx] = "L Y\n"
mutations.append(("M11_sym_on_wrong_comp", m11))

# M12: Put L P 0 1 on a non-empty leaf box
m12 = list(ORIG_LINES); m12[lc_idx] = "L P 0 1\n"
mutations.append(("M12_false_pair_empty", m12))

# M13: Put L A on a (2,2,2,2,2) leaf outside analytic box
c22_idx = next(i for i, l in enumerate(ORIG_LINES) if l.strip() == "CASE 5 10 2 2 2 2 2")
lc22_idx = next(i for i in range(c22_idx, len(ORIG_LINES)) if ORIG_LINES[i].startswith("L C "))
m13 = list(ORIG_LINES); m13[lc22_idx] = "L A\n"
mutations.append(("M13_false_analytic_in_22222", m13))

# M14: Append trailing garbage token
m14 = list(ORIG_LINES) + ["EXTRA\n"]
mutations.append(("M14_trailing_garbage", m14))

passed = 0
for name, mlines in mutations:
    rc, out, err = run_cert(mlines, name)
    first_err = (err.strip().splitlines() or ["(no stderr)"])[0]
    assert rc != 0, f"MUTATION {name} WAS ACCEPTED (rc=0)!!"
    passed += 1
    print(f"  [REJECTED rc={rc}] {name:28s}: {first_err}")

print(f"\nALL {passed}/{len(mutations)} ADVERSARIAL MUTATIONS REJECTED!")
