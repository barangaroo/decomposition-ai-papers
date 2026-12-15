"""
Re-add the per-slice partial sums of the two L=4 runs and compare with the logged values.
Standard library only.   python3 -I check_sums.py DATA_DIR

Each run stores one complex number per slice (unscaled). The value is 2^-48 * sum(real parts);
2^-48 is the scalar prefactor the engine returns for the simplified L=4 network (code/gate_b_gpu.py, run4).
"""
import sys, json, math
from pathlib import Path
d = Path(sys.argv[1])
logged = {}
for line in (d / "gate_b_results.jsonl").read_text().splitlines():
    r = json.loads(line)
    if r.get("stage") == "run4":
        logged[r["tree"]] = (r["value_re"], r["value_im"], r["nslices"], r["hours"])
runs = [("L4_s1cap30_c64.partials.json", "L4_s1_search-then-slice_cap30.tree.pkl"),
        ("L4_s4cap30_c64.partials.json", "L4_s4_search-then-slice_cap30.tree.pkl")]
ok, vals = True, []
for fn, tree in runs:
    p = json.loads((d / fn).read_text())
    re_, im_ = (2.0 ** -48 * math.fsum(v[k] for v in p.values()) for k in (0, 1))
    lr, li, n, h = logged[tree]
    good = len(p) == n and set(map(int, p)) == set(range(n)) and abs(re_ - lr) < 1e-12 and abs(im_ - li) < 1e-12
    ok &= good; vals.append(re_)
    print(("PASS " if good else "FAIL ") + f"{fn}: {len(p)} slices, value {re_:.10f} {im_:+.1e}i, logged {lr:.10f}, {h} h")
diff = abs(vals[0] - vals[1])
good = diff < 5e-7
ok &= good
print(("PASS " if good else "FAIL ") + f"two trees differ by {diff:.2e} (relative {diff / vals[0]:.2e})")
print("RESULT:", "ALL PASS" if ok else "FAILED")
sys.exit(0 if ok else 1)
