"""Master runner for the independent d=19 checks (arXiv:2611.34855, Section 3).

Steps:
1. lower_bound.py     exact check of the 72-line witness            (needs the upstream checkout)
2. coverage.py        6,709 allowed root types from scratch; partition 6,565 + 140 + 4 against the
                      authors' type lists                            (second half needs the upstream checkout)
3. arith_audit.py     Sec 3.1.1, 3.2.2, 3.4.1, 3.4.4, Tables 7 and 8, A2^7 in exact arithmetic
4. stage_bc_audit.py  pure A1^11 F_3 ranks (14,528 signed matrices), A3^8 / A2^12 glue codes, two poset widths
5. stageA_verify.py   standard-library, solver-free exact re-check of every Stage-A certificate in certs/
                      for all 6,705 enumerated types (nothing stored is trusted; no "ok" flag is read)
6. sec36_run.py       Sections 3.6.2-3.6.3 computed live: A3^8 and A2^12 (all marking records, classes under
                      verified isometries, cells and exact cliques, Lemma 3.4 deletions) and the twenty other
                      rooted Niemeier types (first pass, second pass); compared with Tables 9 and 10.
                      Needs numpy, networkx, sympy and ../d18/niemeier.py, ../d18/orbits.py.
7. sec36_verify.py    separate verifier: recomputes every A3^8 / A2^12 representative written by step 6 in the
                      explicit integer model of Section 3.6.2 (no code shared with step 6), and counts the
                      marking records itself
8. sec363_referee.py  second implementation of Section 3.6.3 (written by the referee of step 6): recomputes
                      every first-pass row and every second-pass section of the twenty types and requires
                      equality with the numbers written by step 6

Default: steps 1-8 (steps 1-5 on the certificates already in certs/).
--regen: first regenerate certs/ with the float LP oracle (stageA_lp.py, sharded over --jobs processes;
         needs numpy and scipy), then run the steps. The oracle only proposes; step 5 decides.

Steps 1 and 2 read the authors' files from an upstream checkout (see upstream_inputs.py; --upstream DIR,
or X30_UPSTREAM_DIR, default ../../upstream). If it is absent they are reported as NOT RUN, never as PASS.

Exit status: 0 = every step ran and passed; 1 = at least one step failed; 2 = no failure, but at least one
step was NOT RUN (so this is not a full pass).

Whole default run (steps 1-8): about 420 s wall on the machine below (2026-11-29); the timings that follow
are from 2026-11-28, before steps 6-8 existed.
Measured on 2026-11-28 on an 18-core Apple M5 Max, Python 3.12.13 (oracle: numpy 2.5.5, scipy 1.18.1), 8 worker
processes, two runs each:
  default run, steps 1-5                      26-30 s wall (step 5 alone: 23-27 s; other steps about 3 s)
  step 5 with a single process (--jobs 1)     164 s
  --regen, oracle stage only (8 shards)       46-47 s wall
  --regen, whole run                          72-75 s wall
Regenerating twice gave byte-identical certificate files (484 KB gzip, 9.1 MB uncompressed, 8 shards).
"""
import argparse
import glob
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PY = sys.executable
SKIP_EXIT = 77  # same value as upstream_inputs.SKIP_EXIT

PASS, FAIL, NOT_RUN = "PASS", "FAIL", "NOT RUN"


def run_step(desc, cmd, results):
    print(f"=== {desc} ===", flush=True)
    t0 = time.time()
    rc = subprocess.run(cmd, cwd=HERE).returncode
    status = PASS if rc == 0 else NOT_RUN if rc == SKIP_EXIT else FAIL
    results.append((desc, status, rc, time.time() - t0))
    return status


def regenerate(jobs, results):
    desc = f"0. Regenerate certs/ with the float LP oracle ({jobs} shards)"
    print(f"=== {desc} ===", flush=True)
    t0 = time.time()
    cert_dir = HERE / "certs"
    procs = [subprocess.Popen([PY, "stageA_lp.py", "--start", str(i), "--step", str(jobs), "--out-dir", str(cert_dir), "--quiet"],
                              cwd=HERE) for i in range(jobs)]
    rcs = [p.wait() for p in procs]
    status = PASS if all(rc == 0 for rc in rcs) else FAIL
    if status == PASS:
        # only now drop shard files of an older sharding, so a failed regeneration never empties certs/
        keep = {str(cert_dir / f"stageA_{i}of{jobs}.jsonl.gz") for i in range(jobs)}
        for f in glob.glob(str(cert_dir / "stageA_*.jsonl*")):
            if f not in keep:
                os.remove(f)
    results.append((desc, status, max(rcs, key=abs), time.time() - t0))
    return status


def main():
    ap = argparse.ArgumentParser(description="Run the independent d=19 checks; Stage A is re-verified exactly without a solver.")
    ap.add_argument("--regen", action="store_true",
                    help="regenerate the Stage-A certificates with the float LP oracle before verifying (needs numpy/scipy)")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1), help="worker processes (default: min(8, cores))")
    ap.add_argument("--upstream", default=None, help="path of the authors' repository checkout (steps 1 and 2)")
    args = ap.parse_args()
    up = ["--upstream", args.upstream] if args.upstream else []
    results = []
    t0 = time.time()

    if args.regen:
        regenerate(args.jobs, results)
    run_step("1. Lower bound witness (Asche 72 lines)", [PY, "lower_bound.py"] + up, results)
    run_step("2. Root-type coverage (Table 6)", [PY, "coverage.py"] + up, results)
    run_step("3. Arithmetic audit (Tables 7, 8, A2^7)", [PY, "arith_audit.py"], results)
    run_step("4. Stage B/C algebraic audit (pure A1^11, glue codes, two poset widths)", [PY, "stage_bc_audit.py"], results)
    run_step("5. Stage A: exact solver-free verification of certs/ (6,705 types)",
             [PY, "stageA_verify.py", "--certs", str(HERE / "certs"), "--jobs", str(args.jobs)], results)

    res36 = HERE / "results36"
    st6 = run_step("6. Sections 3.6.2-3.6.3: marked Niemeier sections, computed live",
                   [PY, "sec36_run.py", "--jobs", str(args.jobs), "--write", str(res36)], results)
    if st6 == PASS:
        run_step("7. Section 3.6.2: separate verifier in the integer model", [PY, "sec36_verify.py", str(res36)], results)
        run_step("8. Section 3.6.3: second implementation, all rows and sections",
                 [PY, "sec363_referee.py", str(res36), "--jobs", str(args.jobs)], results)
    else:
        results.append(("7. Section 3.6.2: separate verifier in the integer model", FAIL, 1, 0.0))
        results.append(("8. Section 3.6.3: second implementation, all rows and sections", FAIL, 1, 0.0))

    print("\n=== Summary ===")
    for desc, status, rc, secs in results:
        print(f"{status:8s} {desc}  [exit {rc}, {secs:.1f}s]")
    n_fail = sum(1 for r in results if r[1] == FAIL)
    n_skip = sum(1 for r in results if r[1] == NOT_RUN)
    print(f"total wall time: {time.time() - t0:.1f}s")
    if n_fail:
        print(f"\nD=19 INDEPENDENT CHECKS FAILED ({n_fail} step(s) failed, {n_skip} not run)")
        return 1
    if n_skip:
        print(f"\nD=19 INDEPENDENT CHECKS INCOMPLETE: {len(results) - n_skip} step(s) passed, {n_skip} NOT RUN "
              "(upstream checkout not found). This is not a full pass.")
        return 2
    print("\nALL D=19 INDEPENDENT CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
