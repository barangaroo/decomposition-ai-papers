#!/usr/bin/env python3
"""Recompute every number in the note from the per-crystal tables in ../data.

Standard library only. Usage:  python3 verify/verify.py
Floating point: the inputs are frequencies in THz rounded to 1e-6 by the phonon
pipeline; this script only compares them with two thresholds and counts.

Columns: A = Orb-v3 (orb-v3-conservative-inf-omat), B = MatterSim-v1.0.0-5M.
  omega_min_X_thz          minimum non-acoustic frequency on the exact commensurate
                           q-points of the default supercell ("coarse")
  omega_min_mesh12_X_thz   minimum on the Fourier-interpolated 12x12x12 mesh ("mesh")
  big_comm_X_thz           coarse minimum recomputed with the enlarged supercell
  big_mesh12_X_thz         mesh minimum recomputed with the enlarged supercell
"""
import csv
import math
import os

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "..", "data")
THRESHOLDS = (-0.10, -0.30)
MODELS = (("A", "Orb-v3"), ("B", "MatterSim"))


def load(name):
    with open(os.path.join(DATA, name), newline="") as f:
        return list(csv.DictReader(f))


def num(x):
    return float(x) if x not in ("", None, "nan", "NaN") else None


def wilson(k, n):
    if n == 0:
        return "0/0"
    z = 1.96
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return "%d/%d = %.1f%% (95%% CI %.1f-%.1f)" % (k, n, 100 * p, 100 * max(0.0, c - h), 100 * (c + h))


def pct(k, n):
    return "%d/%d = %.2f%%" % (k, n, 100.0 * k / n)


def is_ox(r):
    return r["is_oxide"] == "True"


def section(db, thr):
    base = load("%s_1k.csv" % db)
    conv = {r["record_id"]: r for r in load("conv_%s.csv" % db)}
    n = len(base)
    print("\n=== %s, threshold %.2f THz, N = %d (both models succeeded) ===" % (db.upper(), thr, n))
    coarse, mesh, corr = {}, {}, {}
    for tag, label in MODELS:
        coarse[tag] = {r["record_id"] for r in base if num(r["omega_min_%s_thz" % tag]) < thr}
        mesh[tag] = {r["record_id"] for r in base if num(r["omega_min_mesh12_%s_thz" % tag]) < thr}
        flips = [r for r in base if r["record_id"] not in coarse[tag] and r["record_id"] in mesh[tag]]
        tested = [r for r in flips if r["record_id"] in conv and conv[r["record_id"]]["status_%s" % tag] == "ok"]
        real, art, unres = [], [], []
        for r in tested:
            c = conv[r["record_id"]]
            bc, bm = num(c["big_comm_%s_thz" % tag]), num(c["big_mesh12_%s_thz" % tag])
            (real if bc < thr else (unres if bm < thr else art)).append(r)
        print("[%s] coarse unstable %s | mesh unstable %s" % (label, pct(len(coarse[tag]), n), pct(len(mesh[tag]), n)))
        print("[%s] mesh-only flips %d, tested with enlarged supercell %d" % (label, len(flips), len(tested)))
        print("[%s]   REAL       %s" % (label, wilson(len(real), len(tested))))
        print("[%s]   ARTIFACT   %s" % (label, wilson(len(art), len(tested))))
        print("[%s]   UNRESOLVED %s" % (label, wilson(len(unres), len(tested))))
        ox = [r for r in tested if is_ox(r)]
        nox = [r for r in tested if not is_ox(r)]
        print("[%s]   REAL among oxide flips     %s" % (label, wilson(sum(1 for r in real if is_ox(r)), len(ox))))
        print("[%s]   REAL among non-oxide flips %s" % (label, wilson(sum(1 for r in real if not is_ox(r)), len(nox))))
        for rule in ("x2", "+1"):
            sub = [r for r in tested if conv[r["record_id"]]["big_rule"] == rule]
            k = sum(1 for r in real if conv[r["record_id"]]["big_rule"] == rule)
            print("[%s]   REAL among flips enlarged by %s  %s" % (label, rule, wilson(k, len(sub))))
        # corrected set: coarse-unstable, or unstable on the exact q-points of the enlarged supercell
        # (any crystal in the convergence table that is not a control)
        extra = {rid for rid, c in conv.items() if c["group"] == "flip" and c["status_%s" % tag] == "ok"
                 and num(c["big_comm_%s_thz" % tag]) < thr}
        corr[tag] = coarse[tag] | (extra & {r["record_id"] for r in base})
        print("[%s] corrected unstable (coarse OR enlarged-supercell exact) %s" % (label, pct(len(corr[tag]), n)))
        cs = [c for c in conv.values() if c["group"] == "ctrl_stable" and c["status_%s" % tag] == "ok"]
        cu = [c for c in conv.values() if c["group"] == "ctrl_unstable" and c["status_%s" % tag] == "ok"]
        print("[%s] controls: stable -> enlarged exact unstable %s ; stable -> enlarged mesh unstable %s ; "
              "unstable -> still unstable %s" % (
                  label,
                  wilson(sum(1 for c in cs if num(c["big_comm_%s_thz" % tag]) < thr), len(cs)),
                  wilson(sum(1 for c in cs if num(c["big_mesh12_%s_thz" % tag]) < thr), len(cs)),
                  wilson(sum(1 for c in cu if num(c["big_comm_%s_thz" % tag]) < thr), len(cu))))
    for name, d in (("coarse", coarse), ("mesh", mesh), ("corrected", corr)):
        print("[both models] %-9s consensus (A and B) %s | union (A or B) %s" % (
            name, pct(len(d["A"] & d["B"]), n), pct(len(d["A"] | d["B"]), n)))
    oxn = sum(1 for r in base if is_ox(r))
    oxids = {r["record_id"] for r in base if is_ox(r)}
    for name, d in (("coarse", coarse), ("mesh", mesh), ("corrected", corr)):
        cons = d["A"] & d["B"]
        print("[both models] %-9s consensus among oxides %s | among non-oxides %s" % (
            name, pct(len(cons & oxids), oxn), pct(len(cons - oxids), n - oxn)))
    return {k: len(v["A"] & v["B"]) for k, v in (("coarse", coarse), ("mesh", mesh), ("corrected", corr))}, n


def pooled_oxide(thr):
    k = t = k2 = t2 = 0
    for db in ("crystoria", "gnome"):
        base = load("%s_1k.csv" % db)
        conv = {r["record_id"]: r for r in load("conv_%s.csv" % db)}
        for tag, _ in MODELS:
            for r in base:
                c = conv.get(r["record_id"])
                if c is None or c["status_%s" % tag] != "ok":
                    continue
                if num(r["omega_min_%s_thz" % tag]) >= thr and num(r["omega_min_mesh12_%s_thz" % tag]) < thr:
                    real = num(c["big_comm_%s_thz" % tag]) < thr
                    if is_ox(r):
                        t += 1
                        k += real
                    else:
                        t2 += 1
                        k2 += real
    print("\n=== POOLED over both databases and both models (model-flip pairs), threshold %.2f ===" % thr)
    print("REAL among oxide flips     %s" % wilson(k, t))
    print("REAL among non-oxide flips %s" % wilson(k2, t2))
    print("REAL among all flips       %s" % wilson(k + k2, t + t2))


def full_sample(thr):
    print("\n=== FULL 10,000-crystal samples, coarse q-points only, threshold %.2f ===" % thr)
    for db in ("crystoria", "gnome"):
        rows = load("%s_10k_coarse.csv" % db)
        k = sum(1 for r in rows if num(r["omega_min_A_thz"]) < thr and num(r["omega_min_B_thz"]) < thr)
        print("%-9s coarse consensus %s" % (db, pct(k, len(rows))))


def agreement(thr):
    print("\n=== AGREEMENT between potentials and control details, threshold %.2f ===" % thr)
    for db in ("crystoria", "gnome"):
        base = {r["record_id"]: r for r in load("%s_1k.csv" % db)}
        conv = load("conv_%s.csv" % db)
        both_flip = both_real = any_real = 0
        for c in conv:
            r = base.get(c["record_id"])
            if c["group"] != "flip" or r is None or c["status_A"] != "ok" or c["status_B"] != "ok":
                continue
            fl = [num(r["omega_min_%s_thz" % t]) >= thr and num(r["omega_min_mesh12_%s_thz" % t]) < thr for t in "AB"]
            re_ = [num(c["big_comm_%s_thz" % t]) < thr for t in "AB"]
            if fl[0] and fl[1]:
                both_flip += 1
                both_real += re_[0] and re_[1]
                any_real += re_[0] or re_[1]
        print("%-9s flips for both potentials %d ; real for both %d ; real for at least one %d" % (
            db, both_flip, both_real, any_real))
        n_flip = sum(1 for c in conv if c["group"] == "flip")
        print("%-9s flip crystals %d : enlarged x2 %d, enlarged +1 %d" % (
            db, n_flip, sum(1 for c in conv if c["group"] == "flip" and c["big_rule"] == "x2"),
            sum(1 for c in conv if c["group"] == "flip" and c["big_rule"] == "+1")))
        for t, label in MODELS:
            lost = [c["big_rule"] for c in conv if c["group"] == "ctrl_unstable" and c["status_%s" % t] == "ok"
                    and num(c["big_comm_%s_thz" % t]) >= thr]
            print("%-9s [%s] unstable controls that became stable: %d, enlargement rules %s" % (db, label, len(lost), lost))


def main():
    for thr in THRESHOLDS:
        full_sample(thr)
        res = {}
        for db in ("crystoria", "gnome"):
            res[db] = section(db, thr)
        pooled_oxide(thr)
        agreement(thr)
        print("\n=== RATIO Crystoria / GNoME2 of two-model consensus rates, threshold %.2f ===" % thr)
        for k in ("coarse", "mesh", "corrected"):
            (c, nc), (g, ng) = (res["crystoria"][0][k], res["crystoria"][1]), (res["gnome"][0][k], res["gnome"][1])
            print("%-9s %.2f%% / %.2f%% = %.2f" % (k, 100.0 * c / nc, 100.0 * g / ng, (c / nc) / (g / ng)))
    print("\n== VERIFY COMPLETE ==")


if __name__ == "__main__":
    main()
