"""Render comparisons.json (from compare_heldout_p2.py) as the Markdown table in PHASE2_REPORT.md Section 5, item 13."""
import json, re, sys
d = json.load(open(sys.argv[1] if len(sys.argv) > 1 else "comparisons.json"))
# Line ranges of the seeds 0-4 version of PHASE2_REPORT.md (SHA256SUMS_P2.txt) -> section labels.
SECTIONS = [(7, 21, "Abstract"), (117, 126, "2.2"), (127, 132, "2.3"), (133, 148, "2.4"), (149, 155, "2.5"),
            (156, 159, "2.6"), (160, 165, "2.7"), (166, 177, "2.8"), (204, 220, "3.3"), (221, 233, "3.4"),
            (234, 302, "4"), (303, 321, "5")]
def secs(lines):
    out = []
    for l in (int(x) for x in str(lines).split(",")):
        lab = next(lab for a, b, lab in SECTIONS if a <= l <= b)
        if lab not in out: out.append(lab)
    return ", ".join(("§" + x) if x[0].isdigit() else x for x in out)
def fp(p):
    if p is None: return "n/a"
    return f"{p:.2g}" if p >= 1e-3 else f"{p:.1e}"
def fd(c, s):
    v = c[s]["diff"]
    if "acc" in c["metric"]: return f"{v*100:+.2f} pp"
    return f"{v:+.3g}"
out = ["| # | Comparison (A vs. B) | Where in paper | Test | Seeds 0–4: Δ, p | Seeds 5–9: Δ, p | Held-out outcome |", "|---:|---|---|:-:|---|---|---|"]
for i, c in enumerate(d["comparisons"], 1):
    t = "W" if c["verdict_test"].startswith("Welch") else "U"
    k = "p_W" if t == "W" else "p_U"
    v = c["verdict_5_9"].replace("n.s. on 0-4, significant on 5-9 (opposite direction)", "n.s. on 0–4; significant in the opposite direction on 5–9").replace("n.s. on both (sign of difference flips)", "n.s. on both; sign flips")
    desc = re.sub(r"omega_7", "ω₇", c["desc"]); desc = re.sub(r"omega", "ω", desc)
    desc = re.sub(r"(\d)pi", r"\1π", desc); desc = re.sub(r"=pi\b", "=π", desc); desc = re.sub(r"\bpi/", "π/", desc)
    desc = re.sub(r"(?<![`\w])([A-Za-z0-9.]*_[A-Za-z0-9_.]*)", r"`\1`", desc)
    out.append(f"| {i} | {desc} | {secs(c['line'])} | {t} | {fd(c,'seeds0_4')}, {fp(c['seeds0_4'][k])} | {fd(c,'seeds5_9')}, {fp(c['seeds5_9'][k])} | {v} |")
print("\n".join(out))
