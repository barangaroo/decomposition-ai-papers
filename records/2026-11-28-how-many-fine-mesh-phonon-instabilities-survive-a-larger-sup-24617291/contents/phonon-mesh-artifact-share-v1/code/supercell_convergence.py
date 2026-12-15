#!/usr/bin/env python3
"""Supercell-convergence test for mesh12-only instabilities (Decision D follow-up).

Question: when a crystal is harmonically stable on the exact commensurate q-points of
its default (mostly 2x2x2) supercell but unstable on the Fourier-interpolated 12x12x12
mesh, is that instability real (lives at a q the small supercell cannot sample) or an
interpolation/truncation artifact?

Test: redo the identical pipeline (run_phonons.process_structure_chunk, read-only) with
each axis repetition doubled (2x2x2 -> 4x4x4), falling back to +1 per axis if doubling
exceeds the atom cap. The doubled supercell's commensurate set CONTAINS the original
one, and is exact (no interpolation) on 8x as many q-points.

  real instability  -> big-supercell commensurate minimum goes below threshold
  artifact          -> big-supercell commensurate AND mesh12 minima are both stable

Modes:
  manifest : pick mesh-only flips + stable and unstable controls (CPU, local)
  run      : run one model on the manifest (Colab GPU), JSONL checkpoint + resume
  analyze  : compare big-supercell results with the original ones (CPU, local)
"""

from __future__ import annotations

import argparse
import ast
import json
import sys
import tarfile
import time
from pathlib import Path

import numpy as np
import pandas as pd

SRC_DIR = Path(__file__).resolve().parent
MODC_DIR = SRC_DIR.parent
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

SEED = 20261128
MAX_ATOMS = 1600
THRESHOLDS = (-0.10, -0.30)


def _diag(s: str) -> list[int]:
    m = np.array(ast.literal_eval(s), dtype=int)
    return [int(x) for x in (np.diag(m) if m.ndim == 2 else m)]


def _big_reps(base: list[int], nsites: int) -> tuple[list[int] | None, str]:
    doubled = [2 * r for r in base]
    if nsites * int(np.prod(doubled)) <= MAX_ATOMS:
        return doubled, "x2"
    plus1 = [r + 1 for r in base]
    if nsites * int(np.prod(plus1)) <= MAX_ATOMS:
        return plus1, "+1"
    return None, "skip_too_large"


def run_manifest(consensus_csv: Path, out_csv: Path, n_stable: int, n_unstable: int) -> None:
    c = pd.read_csv(consensus_csv, low_memory=False)
    m = c[(c.ok_both == True) & c.omega_min_mesh12_A_thz.notna() & c.omega_min_mesh12_B_thz.notna()].copy()  # noqa: E712
    ca, cb = m.omega_min_A_thz, m.omega_min_B_thz
    ma, mb = m.omega_min_mesh12_A_thz, m.omega_min_mesh12_B_thz
    flip = ((ca >= -0.10) & (ma < -0.10)) | ((cb >= -0.10) & (mb < -0.10))
    stable = (ca >= -0.10) & (cb >= -0.10) & (ma >= -0.10) & (mb >= -0.10)
    unstable = (ca < -0.30) & (cb < -0.30)
    rng = np.random.default_rng(SEED)

    def pick(mask: pd.Series, n: int) -> pd.DataFrame:
        sub = m[mask].sort_values("sample_rank")
        if len(sub) <= n:
            return sub
        return sub.iloc[np.sort(rng.choice(len(sub), size=n, replace=False))]

    parts = [
        m[flip].assign(group="flip"),
        pick(stable & ~flip, n_stable).assign(group="ctrl_stable"),
        pick(unstable & ~flip, n_unstable).assign(group="ctrl_unstable"),
    ]
    out = pd.concat(parts, ignore_index=True)
    out["base_reps"] = out.supercell_matrix_A.map(_diag)
    big = [_big_reps(b, int(n)) for b, n in zip(out.base_reps, out.nsites)]
    out["big_reps"] = [json.dumps(b[0]) if b[0] is not None else "" for b in big]
    out["big_rule"] = [b[1] for b in big]
    out["big_atoms"] = [int(n) * int(np.prod(b[0])) if b[0] is not None else 0 for b, n in zip(big, out.nsites)]
    out["base_reps"] = out.base_reps.map(json.dumps)
    cols = [
        "record_id", "sample_rank", "formula", "group", "is_oxide", "nsites", "arity", "spacegroup",
        "min_frequency", "omega_min_A_thz", "omega_min_B_thz", "omega_min_mesh12_A_thz",
        "omega_min_mesh12_B_thz", "softest_qpoint_A", "softest_qpoint_B",
        "base_reps", "big_reps", "big_rule", "big_atoms",
    ]
    out = out[cols].sort_values("big_atoms").reset_index(drop=True)
    out_csv.parent.mkdir(parents=True, exist_ok=True)
    out.to_csv(out_csv, index=False)
    print(out.groupby(["group", "big_rule"]).size())
    print("total", len(out), "runnable", int((out.big_rule != "skip_too_large").sum()),
          "sum big atoms", int(out.big_atoms.sum()))


def run_model(manifest_csv: Path, cif_tar: Path, out_dir: Path, model: str, chunk_size: int,
              max_items: int | None, time_budget_sec: float | None) -> None:
    from phonon_core import cif_bytes_to_atoms
    from run_phonons import PotentialEngine, append_jsonl, load_completed_ids, process_structure_chunk

    t0 = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    jsonl = out_dir / f"supercell_conv_{model}.jsonl"
    man = pd.read_csv(manifest_csv)
    man = man[man.big_rule != "skip_too_large"]
    done = load_completed_ids(jsonl) if jsonl.exists() else set()
    pend = man[~man.record_id.astype(str).isin(done)]
    if max_items is not None:
        pend = pend.iloc[:max_items]
    print(f"[conv/{model}] manifest={len(man)} done={len(done)} pending={len(pend)}", flush=True)
    if len(pend) == 0:
        return
    need = set(pend.record_id.astype(str))
    cifs: dict[str, bytes] = {}
    with tarfile.open(cif_tar, "r:gz") as tf:
        for mem in tf.getmembers():
            if mem.isfile() and Path(mem.name).stem in need:
                f = tf.extractfile(mem)
                if f is not None:
                    cifs[Path(mem.name).stem] = f.read()
    engine = PotentialEngine(model, device="auto")
    n_done = 0
    for s in range(0, len(pend), chunk_size):
        if time_budget_sec is not None and time.time() - t0 >= time_budget_sec:
            print("[conv] time budget reached; stopping cleanly", flush=True)
            break
        sub = pend.iloc[s : s + chunk_size]
        items, fails = [], []
        for _, row in sub.iterrows():
            rid = str(row.record_id)
            try:
                reps = json.loads(row.big_reps)
                items.append({
                    "material_id": rid,
                    "atoms": cif_bytes_to_atoms(cifs[rid]),
                    "supercell_matrix": np.diag(reps),
                    "meta": {"group": str(row.group), "big_rule": str(row.big_rule),
                             "base_reps": json.loads(row.base_reps), "big_reps": reps},
                })
            except Exception as exc:  # isolate per-structure failures
                fails.append({"material_id": rid, "model": model, "status": "failed", "error": f"prep: {exc}"})
        recs = process_structure_chunk(
            engine, items, do_relax=True, fmax=0.005, max_relax_steps=300, displacement=0.01,
            is_plusminus=True, compute_mesh12=True,
        )
        append_jsonl(jsonl, fails + recs)
        n_done += len(sub)
        ok = sum(1 for r in recs if r.get("status") == "ok")
        print(f"  [conv/{model}] +{n_done}/{len(pend)} ok={ok}/{len(sub)} {time.time() - t0:.0f}s", flush=True)


def _wilson(k: int, n: int) -> str:
    if n == 0:
        return "n/a"
    z = 1.96
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * np.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return f"{k}/{n} = {100 * p:.1f}% (95% CI {100 * (c - h):.1f}-{100 * (c + h):.1f})"


def run_analyze(manifest_csv: Path, out_dir: Path) -> None:
    man = pd.read_csv(manifest_csv)
    res: dict = {"manifest_n": int(len(man)), "skipped_too_large": int((man.big_rule == "skip_too_large").sum())}
    for model, tag in (("orb_v3", "A"), ("mattersim", "B")):
        p = out_dir / f"supercell_conv_{model}.jsonl"
        if not p.exists():
            continue
        rows = [json.loads(x) for x in p.read_text().splitlines() if x.strip()]
        r = pd.DataFrame([
            {"record_id": x["material_id"], "status": x.get("status"),
             "big_comm": x.get("omega_min_non_acoustic_thz", x.get("omega_min_non_ac_thz")),
             "big_mesh": x.get("omega_min_mesh12_non_gamma_thz"),
             "big_softest_q": json.dumps(x.get("softest_qpoint")) if x.get("softest_qpoint") is not None else None,
             "n_super_atoms": x.get("n_super_atoms")}
            for x in rows
        ]).drop_duplicates("record_id", keep="last")
        d = man.merge(r, on="record_id", how="inner")
        d = d[d.status == "ok"]
        d.to_csv(out_dir / f"supercell_conv_{model}_joined.csv", index=False)
        block: dict = {"n_ok": int(len(d))}
        for thr in THRESHOLDS:
            key = f"thr_{thr:+.2f}"
            oc, om = d[f"omega_min_{tag}_thz"], d[f"omega_min_mesh12_{tag}_thz"]
            fl = d[(oc >= thr) & (om < thr)]
            b = {
                "model_flips_tested": int(len(fl)),
                "REAL: big commensurate unstable": _wilson(int((fl.big_comm < thr).sum()), len(fl)),
                "ARTIFACT: big commensurate and big mesh12 both stable":
                    _wilson(int(((fl.big_comm >= thr) & (fl.big_mesh >= thr)).sum()), len(fl)),
                "UNRESOLVED: big commensurate stable, big mesh12 still unstable":
                    _wilson(int(((fl.big_comm >= thr) & (fl.big_mesh < thr)).sum()), len(fl)),
            }
            for name, sub in (("oxide", fl[fl.is_oxide == True]), ("non_oxide", fl[fl.is_oxide != True])):  # noqa: E712
                b[f"REAL among {name} flips"] = _wilson(int((sub.big_comm < thr).sum()), len(sub))
            for rule in ("x2", "+1"):
                sub = fl[fl.big_rule == rule]
                b[f"REAL among flips run at {rule}"] = _wilson(int((sub.big_comm < thr).sum()), len(sub))
            cs = d[(d.group == "ctrl_stable")]
            cu = d[(d.group == "ctrl_unstable")]
            b["control stable -> big commensurate unstable"] = _wilson(int((cs.big_comm < thr).sum()), len(cs))
            b["control stable -> big mesh12 unstable"] = _wilson(int((cs.big_mesh < thr).sum()), len(cs))
            b["control unstable -> big commensurate still unstable"] = _wilson(int((cu.big_comm < thr).sum()), len(cu))
            block[key] = b
        res[model] = block
    (out_dir / "supercell_conv_summary.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res, indent=1))


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", required=True, choices=["manifest", "run", "analyze"])
    ap.add_argument("--consensus-csv", type=Path,
                    default=MODC_DIR / "results" / "crystoria_control" / "crystoria_10k_consensus.csv")
    ap.add_argument("--cif-tar", type=Path,
                    default=MODC_DIR / "data" / "crystoria_control" / "crystoria_sample_10k_cifs.tar.gz")
    ap.add_argument("--out-dir", type=Path, default=MODC_DIR / "results" / "supercell_convergence")
    ap.add_argument("--manifest", type=Path, default=None)
    ap.add_argument("--model", default="orb_v3", choices=["orb_v3", "mattersim", "lj_mock", "emt_mock"])
    ap.add_argument("--chunk-size", type=int, default=4)
    ap.add_argument("--max-items", type=int, default=None)
    ap.add_argument("--time-budget-sec", type=float, default=None)
    ap.add_argument("--n-stable", type=int, default=40)
    ap.add_argument("--n-unstable", type=int, default=30)
    a = ap.parse_args()
    man = a.manifest or (a.out_dir / "supercell_conv_manifest.csv")
    if a.mode == "manifest":
        run_manifest(a.consensus_csv, man, a.n_stable, a.n_unstable)
    elif a.mode == "run":
        run_model(man, a.cif_tar, a.out_dir, a.model, a.chunk_size, a.max_items, a.time_budget_sec)
    else:
        run_analyze(man, a.out_dir)


if __name__ == "__main__":
    main()
