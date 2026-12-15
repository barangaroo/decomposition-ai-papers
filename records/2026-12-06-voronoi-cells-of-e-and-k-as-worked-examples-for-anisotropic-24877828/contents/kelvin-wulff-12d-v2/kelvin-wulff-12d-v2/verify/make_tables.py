#!/usr/bin/env python3
"""Write the LaTeX tables of the paper from data/exact_table.json and data/mc_estimates_1e6.json,
and print, per dimension, the gap between the lowest and the second-lowest Monte Carlo estimate in
units of the combined standard error, separately for samplers A and B.  Prints no verdict."""
import json, math, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(HERE, "..")
ex = json.load(open(os.path.join(ROOT, "data", "exact_table.json")))["values"]
mc = json.load(open(os.path.join(ROOT, "data", sys.argv[1] if len(sys.argv) > 1 else "mc_estimates_1e6.json")))
TEX = {"Lambda9": r"$\Lambda_{9}$", "Lambda10": r"$\Lambda_{10}$", "K10": r"$K_{10}$", "Lambda11max": r"$\Lambda_{11}^{\max}$",
       "Lambda11min": r"$\Lambda_{11}^{\min}$", "K11": r"$K_{11}$", "Lambda12max": r"$\Lambda_{12}^{\max}$",
       "Lambda12mid": r"$\Lambda_{12}^{\mathrm{mid}}$", "Lambda12min": r"$\Lambda_{12}^{\min}$", "K12": r"$K_{12}$",
       "Lambda13max": r"$\Lambda_{13}^{\max}$", "Lambda13mid": r"$\Lambda_{13}^{\mathrm{mid}}$", "Lambda13min": r"$\Lambda_{13}^{\min}$",
       "Lambda13max*": r"$(\Lambda_{13}^{\max})^*$", "Lambda13mid*": r"$(\Lambda_{13}^{\mathrm{mid}})^*$",
       "Lambda13min*": r"$(\Lambda_{13}^{\min})^*$", "Lambda14": r"$\Lambda_{14}$", "Lambda14*": r"$\Lambda_{14}^*$",
       "Lambda15": r"$\Lambda_{15}$", "Lambda15*": r"$\Lambda_{15}^*$", "D9+": r"$D_9^+$ (non-lattice)",
       "E8": r"$E_8$ (control)", "D9": r"$D_9$ (control)", "A9": r"$A_9$ (control)"}
def tex(name):
    if name in TEX: return TEX[name]
    if name.endswith("*") and name.startswith("A"): return f"$A_{{{name[1:-1]}}}^*$"
    if name.endswith("+"): return f"$D_{{{name[1:-1]}}}^+$"
    if "[" in name:
        n, s = name[1:].split("["); return f"$A_{{{n}}}[{s[:-1]}]$"
    return name
rows = sorted(mc["rows"], key=lambda r: (r["n"], r["A"][0]))
# exact table
with open(os.path.join(ROOT, "paper", "table_exact.tex"), "w") as f:
    f.write("\\begin{center}\n\\begin{tabular}{rllll}\n\\toprule\n$n$ & $E_8$ & $D_n$ & $A_n$ & $\\mathbb{Z}^n$\\\\\n\\midrule\n")
    for n in range(8, 16):
        v = ex[str(n)]
        e8 = v.get("E", "")
        f.write(f"{n} & {e8} & {v['D']} & {v['A']} & {v['Z']}\\\\\n")
    f.write("\\bottomrule\n\\end{tabular}\n\\end{center}\n")
# exact values available for some Monte Carlo rows (controls and A_n^*)
def exact_of(r):
    v = ex.get(str(r["n"]), {})
    nm = r["name"]
    if nm == "E8": return v.get("E")
    if nm == "D9": return v.get("D")
    if nm == "A9": return v.get("A")
    if nm.startswith("A") and nm.endswith("*"): return v.get("Astar")
    return None
# mc table
with open(os.path.join(ROOT, "paper", "table_mc.tex"), "w") as f:
    f.write("{\\footnotesize\\setlength{\\tabcolsep}{4pt}\n\\begin{longtable}{rlrrllll}\n\\toprule\n$n$ & point set & kiss & rel. & sampler A & sampler B & vol.\\ (B) & exact\\\\\n\\midrule\n\\endhead\n")
    last = None
    for r in rows:
        if last is not None and r["n"] != last: f.write("\\midrule\n")
        last = r["n"]
        kiss = r.get("kissing", "")
        rel = r.get("relevant_vectors", r.get("facets_hit", ""))
        e = exact_of(r); ex_s = f"{float(e):.6f}" if e else "---"
        f.write(f"{r['n']} & {tex(r['name'])} & {kiss} & {rel} & ${r['A'][0]:.6f}\\pm{r['A'][1]:.6f}$ & "
                f"${r['B'][0]:.6f}\\pm{r['B'][1]:.6f}$ & {r['B_volume_check']:.4f} & {ex_s}\\\\\n")
    f.write("\\bottomrule\n\\end{longtable}\n}\n")
# gaps
print("Per dimension: lowest and second-lowest estimate among all rows of that dimension, controls included (lattices only,")
print("and separately including the non-lattice D9+); gap / combined standard error, for samplers A and B.")
for n in range(8, 16):
    for incl in (False, True):
        R = [r for r in mc["rows"] if r["n"] == n and (incl or r["name"] != "D9+")]
        if incl and not any(r["name"] == "D9+" for r in R): continue
        if len(R) < 2: continue
        out = []
        for s in ("A", "B"):
            srt = sorted(R, key=lambda r: r[s][0]); a, b = srt[0], srt[1]
            z = (b[s][0] - a[s][0]) / math.hypot(a[s][1], b[s][1])
            out.append(f"{s}: lowest {a['name']} {a[s][0]:.6f}, next {b['name']} {b[s][0]:.6f}, gap {b[s][0]-a[s][0]:.6f} = {z:.1f} combined SE")
        print(f"n={n}{' (incl. D9+)' if incl else ''}: " + " | ".join(out))
# best value per dimension (lattices only) and the 9 -> 10 comparison used in the paper's remark
best = {}
for n in range(9, 16):
    R = [r for r in mc["rows"] if r["n"] == n and r["name"] != "D9+"]
    best[n] = min(R, key=lambda r: r["A"][0])
print("Lowest lattice estimate per dimension (sampler A): " +
      ", ".join(f"{n}: {best[n]['name']} {best[n]['A'][0]:.6f}" for n in best))
a, b = best[9], next(r for r in mc["rows"] if r["name"] == "D10+")
for s in ("A", "B"):
    g = a[s][0] - b[s][0]
    print(f"D10+ below the lowest 9-dimensional lattice ({a['name']}), sampler {s}: gap {g:.6f} = {g / math.hypot(a[s][1], b[s][1]):.1f} combined SE")
# dual below primal in dimensions 13-15
for p in ("Lambda13max", "Lambda13mid", "Lambda13min", "Lambda14", "Lambda15"):
    P = next(r for r in mc["rows"] if r["name"] == p); D = next(r for r in mc["rows"] if r["name"] == p + "*")
    print(f"{p}* vs {p}: " + " | ".join(f"{s}: {P[s][0]-D[s][0]:.6f} = {(P[s][0]-D[s][0]) / math.hypot(P[s][1], D[s][1]):.1f} SE" for s in ("A", "B")))
# agreement of the samplers with the exact values (controls and A_n^*)
dev = []
for r in mc["rows"]:
    e = exact_of(r)
    if e:
        for smp in ("A", "B"):
            if r[smp][1] > 0: dev.append((abs(r[smp][0] - float(e)) / r[smp][1], r["name"], smp))
print(f"rows with exact values: max |estimate - exact| / SE = {max(dev)[0]:.2f} ({max(dev)[1]}, sampler {max(dev)[2]}); {len(dev)} comparisons")
zmax = max(abs(r["z_A_minus_B"]) for r in mc["rows"])
print(f"max |A - B| / combined SE over all rows: {zmax:.2f}; rows: {len(mc['rows'])}; elapsed {mc['elapsed_seconds']} s")
open(os.path.join(ROOT, "paper", "zmax.tex"), "w").write(f"{zmax:.1f}")
open(os.path.join(ROOT, "paper", "runtime.tex"), "w").write(f"{round(mc['elapsed_seconds'] / 60)} ")
