"""
Independent check of the L=4 circuit rule used by ole_engine.extract_trotter_model (F1, Gate C follow-up).
Shares no code with ole_engine: works on the raw text of the tracker's QASM files.

Claim tested: the tracker's 49-qubit circuit at depth L is
  4 segments, each = 1 boundary block + 5 head blocks + (L-1) copies of a 6-block period, plus a final block
(blocks = barrier-separated groups of lines), with the SAME blocks at every L.
Checked as text, line for line, in both directions (L=3 -> L=6 and L=6 -> L=3), and against the
instance names 49x648 (L=3) and 49x1296 (L=6), which give 216 CZ gates per unit of L.

  python -I check_l4_circuit.py QASM_DIR
"""
import sys, re, hashlib
from pathlib import Path

def blocks(path):
    out, cur, in_def = [], [], False
    for raw in Path(path).read_text().splitlines():
        s = " ".join(raw.split())
        if not s or s.startswith(("//", "OPENQASM", "include", "qubit")):
            continue
        if s.startswith("gate "):
            in_def = "}" not in s; continue
        if in_def:
            in_def = "}" not in s; continue
        if s.startswith("barrier"):
            if cur: out.append(tuple(cur)); cur = []
            continue
        cur.append(s)
    if cur: out.append(tuple(cur))
    return out

def synth(b, Lsrc, L):
    """Rebuild depth L from the blocks of a depth-Lsrc file."""
    seg = 6 * Lsrc                      # blocks per segment incl. its leading boundary block
    res = []
    for k in range(4):
        o = k * seg
        res += [b[o]] + b[o + 1:o + 6] + b[o + 6:o + 12] * (L - 1)
    return res + [b[4 * seg]]

def ncz(bl): return sum(1 for blk in bl for l in blk if l.startswith("cz "))
def digest(bl): return hashlib.sha256("\n".join("|".join(x) for x in bl).encode()).hexdigest()[:16]

d = Path(sys.argv[1])
b3 = blocks(d / "49Q_OLE_circuit_L_3_b_0.25_delta0.15.qasm")
b6 = blocks(d / "49Q_OLE_circuit_L_6_b_0.25_delta0.15.qasm")
ok = True
def chk(name, cond, extra=""):
    global ok; ok &= bool(cond); print(("PASS " if cond else "FAIL ") + name + (" " + extra if extra else ""))

chk("block counts 24L+1", len(b3) == 73 and len(b6) == 145, f"(L3={len(b3)}, L6={len(b6)})")
chk("CZ counts match instance names", ncz(b3) == 648 and ncz(b6) == 1296, f"(L3={ncz(b3)}, L6={ncz(b6)})")
chk("L=3 file reproduces itself under the rule", synth(b3, 3, 3) == b3)
chk("L=6 rebuilt from L=3 blocks == L=6 file (text)", synth(b3, 3, 6) == b6)
chk("L=3 rebuilt from L=6 blocks == L=3 file (text)", synth(b6, 6, 3) == b3)
chk("every period copy inside L=6 is identical", all(
    b6[k*36 + 6 + 6*j: k*36 + 12 + 6*j] == b6[k*36 + 6: k*36 + 12] for k in range(4) for j in range(5)))
a4, c4 = synth(b3, 3, 4), synth(b6, 6, 4)
chk("L=4 from L=3 blocks == L=4 from L=6 blocks", a4 == c4)
chk("L=4 has 97 blocks and 864 CZ", len(a4) == 97 and ncz(a4) == 864, f"(blocks={len(a4)}, cz={ncz(a4)})")
qs = sorted({int(q) for blk in a4 for l in blk for q in re.findall(r"q\[(\d+)\]", l)})
chk("L=4 acts on the same 49 qubits", len(qs) == 49 and {52, 59, 72} <= set(qs))
print("L=4 gate lines:", sum(len(x) for x in a4), "sha256[:16]:", digest(a4))
print("RESULT:", "ALL PASS" if ok else "FAILED")
sys.exit(0 if ok else 1)
