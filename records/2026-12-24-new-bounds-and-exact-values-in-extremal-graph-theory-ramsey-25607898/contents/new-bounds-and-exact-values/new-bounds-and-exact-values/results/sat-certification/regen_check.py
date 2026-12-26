#!/usr/bin/env python3
"""Regenerate and re-check every unsatisfiability proof behind the exact values of
ex(m,n;{C4,C6}) (girth >= 8) and ex(m,n;{C4,C6,C8}) (girth >= 10) certified in this archive.

Cells re-checked:
  g8  : all 423 rows of certified_cells.csv (fam 46 = no C4/C6, fam 4 = no C4), encoded with
        encode.py m n unsat_at fam out.cnf rowdeg coldeg  (the recorded parameters).
  g10 : all rows of ../bipartite-girth10-rect/certified_upper.csv and
        ../bipartite-girth10-rect/certify/aux_certified.csv, encoded with
        certify/encode.py m n ex+1 out.cnf <encode_args from certify/degree_bounds.csv>.

For each cell: encode the CNF, compare its sha256 with the recorded cnf_sha, solve it with
CaDiCaL (-q --unsat --lrat --binary=false), stream the LRAT proof through two FIFOs (this
process counts and hashes the bytes on the way) into cake_lpr, and record the verdict.
The proof never touches the disk; the CNF is deleted after the cell finishes.

Results go to sat-certification/regen_<date>.csv (g8) and
bipartite-girth10-rect/certify/regen_<date>.csv (g10).  A rerun resumes: cells that already
have 's VERIFIED UNSAT' in the results file are skipped.

After the runs (or with --final-only) the script checks, with assertions, that each of the
37 values of version 1 of the paper (v1_theorem_cells_girth8.tex, v1_theorem_cells_girth10.tex) and every cell
its degree conditions depend on (transitively) has a fresh 's VERIFIED UNSAT', and prints
one line  ALL 37 THEOREM CELLS AND THEIR DEPENDENCIES HAVE A RECORDED VERDICT 's VERIFIED UNSAT': True/False.
With --final-only it solves nothing: it reads the results files of the earlier run.

Usage:
  python3 regen_check.py WORKDIR [--jobs=N] [--set=g8|g10|all] [--timeout=SECONDS]
         [--cadical=PATH] [--cake=PATH] [--python=PATH] [--date=YYYY-MM-DD] [--final-only]
Tool paths can also be given by the environment variables CADICAL, CAKE_LPR and
REGEN_PYTHON (a Python with python-sat, used to run the encoders).  Defaults: cadical and
cake_lpr on PATH, and the Python running this script.
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv
import hashlib
import os
import re
import resource
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))          # results/sat-certification
RES = os.path.dirname(HERE)                                 # results
ROOT = os.path.dirname(RES)                                 # archive root
G10 = os.path.join(RES, "bipartite-girth10-rect")
G10C = os.path.join(G10, "certify")
FIELDS = ["set", "fam", "m", "n", "value", "E", "encode_args", "cnf_sha_recorded", "cnf_sha",
          "sha_match", "cnf_bytes", "proof_bytes", "proof_sha", "solve_s", "check_s",
          "cpu_s", "cadical_rc", "verdict", "date"]
VERIFIED = "s VERIFIED UNSAT"
LOCK = threading.Lock()


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def g8_cells():
    out = []
    for r in csv.DictReader(open(os.path.join(HERE, "certified_cells.csv"))):
        out.append(dict(set="g8", fam=r["fam"], m=int(r["m"]), n=int(r["n"]),
                        value=int(r["value"]), E=int(r["unsat_at"]),
                        args=[r["rowdeg"], r["coldeg"]], cnf_sha=r["cnf_sha"],
                        est=float(r["solve_s"] or 0)))
    return out


def g10_args():
    d = {}
    for r in csv.DictReader(open(os.path.join(G10C, "degree_bounds.csv"))):
        d[int(r["m"]), int(r["n"]), int(r["E"])] = (r["encode_args"].split(),
                                                     r["derived_from"].split())
    return d


def g10_cells():
    args = g10_args()
    out = []
    for path in (os.path.join(G10, "certified_upper.csv"), os.path.join(G10C, "aux_certified.csv")):
        for r in csv.DictReader(open(path)):
            m, n, ex = int(r["m"]), int(r["n"]), int(r["ex"])
            out.append(dict(set="g10", fam="468", m=m, n=n, value=ex, E=ex + 1,
                            args=args.get((m, n, ex + 1), ([], []))[0], cnf_sha=r["cnf_sha"],
                            est=float(r["solve_seconds"] or 0)))
    return out


def encode_cmd(cfg, c, cnf):
    if c["set"] == "g8":
        return [cfg["python"], os.path.join(HERE, "encode.py"), str(c["m"]), str(c["n"]),
                str(c["E"]), c["fam"], cnf] + c["args"]
    return [cfg["python"], os.path.join(G10C, "encode.py"), str(c["m"]), str(c["n"]),
            str(c["E"]), cnf] + c["args"]


def wait_rusage(p, deadline=None):
    """Wait for p with os.wait4; returns (returncode, cpu seconds, timed_out)."""
    timed_out = False
    while True:
        pid, status, ru = os.wait4(p.pid, os.WNOHANG)
        if pid == p.pid:
            break
        if deadline is not None and time.time() > deadline and not timed_out:
            timed_out = True
            p.kill()
        time.sleep(0.2)
    rc = os.waitstatus_to_exitcode(status)
    p.returncode = rc
    return rc, ru.ru_utime + ru.ru_stime, timed_out


def unblock_fifo(path):
    """If a thread is blocked opening `path` for reading, let it through (and see EOF)."""
    try:
        fd = os.open(path, os.O_WRONLY | os.O_NONBLOCK)
        os.close(fd)
    except OSError:
        pass


def run_cell(cfg, c):
    tag = "%s_%s_%d_%d_%d" % (c["set"], c["fam"], c["m"], c["n"], c["E"])
    cnf = os.path.join(cfg["work"], tag + ".cnf")
    f1, f2 = cnf[:-4] + ".fifo1", cnf[:-4] + ".fifo2"
    rec = dict(set=c["set"], fam=c["fam"], m=c["m"], n=c["n"], value=c["value"], E=c["E"],
               encode_args=" ".join(c["args"]), cnf_sha_recorded=c["cnf_sha"],
               date=cfg["date"])
    t_enc = time.time()
    e = subprocess.run(encode_cmd(cfg, c, cnf), stdout=subprocess.DEVNULL,
                       stderr=subprocess.PIPE, text=True)
    if e.returncode != 0:
        rec.update(verdict="ENCODER FAILED: " + e.stderr.strip()[-200:].replace("\n", " "),
                   sha_match="", cnf_sha="", solve_s=0, check_s=0, cpu_s=0)
        if os.path.exists(cnf):
            os.remove(cnf)
        return rec
    h = sha_file(cnf)
    rec.update(cnf_sha=h, sha_match=str(h == c["cnf_sha"]), cnf_bytes=os.path.getsize(cnf))
    for fp in (f1, f2):
        if os.path.exists(fp):
            os.remove(fp)
        os.mkfifo(fp)
    heap = 6000 if rec["cnf_bytes"] >= 100_000_000 else 3000
    ck = subprocess.Popen([cfg["cake"], "--CML_HEAP_SIZE=%d" % heap, cnf, f2],
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    t0 = time.time()
    p = subprocess.Popen([cfg["cadical"], "-q", "--unsat", "--lrat", "--binary=false", cnf, f1],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    hp = hashlib.sha256()
    nbytes = [0]
    perr = []

    def pump():
        try:
            with open(f1, "rb") as src, open(f2, "wb") as dst:
                while True:
                    b = src.read(1 << 22)
                    if not b:
                        break
                    hp.update(b)
                    nbytes[0] += len(b)
                    dst.write(b)
        except Exception as ex:  # cake_lpr exited early, etc.
            perr.append(repr(ex))

    th = threading.Thread(target=pump, daemon=True)
    th.start()
    # drain cadical stdout in a thread so it cannot block
    pout = []
    tpo = threading.Thread(target=lambda: pout.append(p.stdout.read()), daemon=True)
    tpo.start()
    rc, cpu1, timed_out = wait_rusage(p, t0 + cfg["timeout"])
    solve_s = time.time() - t0
    tpo.join(timeout=60)
    if rc != 20:
        unblock_fifo(f1)       # cadical may never have opened the proof FIFO
    th.join(timeout=600 if rc == 20 else 30)
    if th.is_alive():
        unblock_fifo(f2)
    kout = []
    tko = threading.Thread(target=lambda: kout.append(ck.stdout.read()), daemon=True)
    tko.start()
    krc, cpu2, _ = wait_rusage(ck, time.time() + (7200 if rc == 20 else 30))
    tko.join(timeout=60)
    check_s = time.time() - t0 - solve_s
    for fp in (f1, f2, cnf):
        if os.path.exists(fp):
            os.remove(fp)
    out = (pout[0] if pout else b"").decode(errors="replace").strip()
    kl = (kout[0] if kout else b"").decode(errors="replace").strip().splitlines()
    if timed_out:
        verdict = "TIMEOUT %ds" % cfg["timeout"]
    elif rc != 20:
        verdict = "SOLVER rc=%d %s" % (rc, out[:80].replace("\n", " "))
    else:
        verdict = kl[-1].strip() if kl else "(no checker output)"
        if krc != 0:
            verdict += " rc=%d" % krc
        if perr:
            verdict += " pump_error=%s" % perr[0][:80]
    rec.update(proof_bytes=nbytes[0], proof_sha=hp.hexdigest() if nbytes[0] else "",
               solve_s="%.1f" % solve_s, check_s="%.1f" % check_s, cpu_s="%.1f" % (cpu1 + cpu2),
               cadical_rc=rc, verdict=verdict)
    return rec


def load_results(path):
    d = {}
    if os.path.exists(path):
        for r in csv.DictReader(open(path)):
            d[r["fam"], int(r["m"]), int(r["n"]), int(r["E"])] = r   # last row wins
    return d


def run_all(cfg, groups):
    """groups: list of (cells, results path).  One pool over all cells, largest first."""
    todo, writers, files = [], {}, []
    for cells, outpath in groups:
        done = load_results(outpath)
        t = [c for c in cells
             if done.get((c["fam"], c["m"], c["n"], c["E"]), {}).get("verdict") != VERIFIED]
        print("%s: %d cells, %d already verified in %s, %d to run"
              % (cells[0]["set"] if cells else "-", len(cells), len(cells) - len(t),
                 os.path.relpath(outpath, ROOT), len(t)), flush=True)
        new = not os.path.exists(outpath)
        f = open(outpath, "a", newline="")
        files.append(f)
        w = csv.DictWriter(f, fieldnames=FIELDS, extrasaction="ignore")
        if new:
            w.writeheader()
            f.flush()
        for c in t:
            c["out"] = (w, f)
        todo += t
    todo.sort(key=lambda c: -c["est"])      # largest recorded solve time first
    t0 = time.time()
    with ThreadPoolExecutor(max_workers=cfg["jobs"]) as ex:
        futs = {ex.submit(run_cell, cfg, c): c for c in todo}
        for k, fu in enumerate(as_completed(futs), 1):
            c = futs[fu]
            try:
                r = fu.result()
            except Exception as e:
                r = dict(set=c["set"], fam=c["fam"], m=c["m"], n=c["n"], value=c["value"],
                         E=c["E"], encode_args=" ".join(c["args"]),
                         cnf_sha_recorded=c["cnf_sha"], verdict="ERROR " + repr(e)[:100],
                         date=cfg["date"])
            w, f = c["out"]
            with LOCK:
                w.writerow(r)
                f.flush()
            print("[%d/%d %.0fs] %s fam=%s (%d,%d) E=%d sha_match=%s solve=%ss check=%ss %s"
                  % (k, len(todo), time.time() - t0, r["set"], r["fam"], r["m"], r["n"], r["E"],
                     r.get("sha_match"), r.get("solve_s"), r.get("check_s"), r["verdict"]),
                  flush=True)
    for f in files:
        f.close()


# ---------------------------------------------------------------- final check

def theorem_cells(path):
    txt = open(path).read()
    return [(int(a), int(b), int(v)) for a, b, v in re.findall(r"\((\d+),(\d+)\)\{:\}(\d+)", txt)]


def norm(a, b):
    return (min(a, b), max(a, b))


def final_check(out8, out10):
    ok = True
    problems = []

    def need(cond, msg):
        nonlocal ok
        if not cond:
            ok = False
            problems.append(msg)

    # ---- girth >= 8 (fam 46) and its chain
    # the 37 values of version 1 of the paper, whose whole certification chain this script regenerates (version 2 proves more
    # values by further methods; those are checked in results/proofs-of-exact-values)
    t8 = theorem_cells(os.path.join(HERE, "v1_theorem_cells_girth8.tex"))
    t10 = theorem_cells(os.path.join(HERE, "v1_theorem_cells_girth10.tex"))
    need(len(t8) == 13, "v1_theorem_cells_girth8.tex lists %d cells, expected 13" % len(t8))
    need(len(t10) == 24, "v1_theorem_cells_girth10.tex lists %d cells, expected 24" % len(t10))
    rows8 = {}
    for r in csv.DictReader(open(os.path.join(HERE, "certified_cells.csv"))):
        rows8[r["fam"], int(r["m"]), int(r["n"])] = r
    fresh8 = load_results(out8)
    need(fresh8 and all(r.get("sha_match") == "True" for r in fresh8.values()),
         "a girth-8/C4 regenerated CNF does not have its recorded SHA-256")
    seen8 = set()
    stack = [("46", a, b, v) for a, b, v in t8]
    while stack:
        fam, a, b, v = stack.pop()
        key = (fam,) + norm(a, b)
        if key in seen8:
            continue
        seen8.add(key)
        r = rows8.get(key)
        need(r is not None, "g8 cell %s not in certified_cells.csv" % (key,))
        if r is None:
            continue
        need(int(r["value"]) == v, "g8 %s: value %s, cited %d" % (key, r["value"], v))
        E = int(r["unsat_at"])
        need(E == int(r["value"]) + 1, "g8 %s: unsat_at != value+1" % (key,))
        fr = fresh8.get((fam, key[1], key[2], E))
        need(fr is not None and fr["verdict"] == VERIFIED,
             "g8 %s E=%d: no fresh %s" % (key, E, VERIFIED))
        m, n = key[1], key[2]
        # degree conditions: rowdeg = E - V(m-1,n), coldeg = E - V(m,n-1), floored at 0
        for dep, (mm, nn), deg in (("dep_rows", (m - 1, n), "rowdeg"),
                                   ("dep_cols", (m, n - 1), "coldeg")):
            dv = r[dep].strip()
            if dv == "":
                need(int(r[deg]) == 0, "g8 %s: %s>0 with no dependency" % (key, deg))
                continue
            need(int(r[deg]) == max(E - int(dv), 0), "g8 %s: %s inconsistent" % (key, deg))
            if min(mm, nn) == 0:
                need(int(dv) == 0, "g8 %s: empty-side dependency nonzero" % (key,))
                continue
            stack.append((fam, mm, nn, int(dv)))

    # ---- girth >= 10 and its chain
    vals10 = {}
    for path in (os.path.join(G10, "certified_upper.csv"), os.path.join(G10C, "aux_certified.csv")):
        for r in csv.DictReader(open(path)):
            vals10[int(r["m"]), int(r["n"])] = int(r["ex"])
    args10 = g10_args()
    deps10 = {}
    for r in csv.DictReader(open(os.path.join(G10C, "deps.csv"))):
        deps10[int(r["m"]), int(r["n"])] = (int(r["ex"]), int(r["E"]), r["dependencies"])
    plus = dict(rowmin=0, colmin=0, edgesum=1, rowpair=0, colpair=0, rcr=2, crc=2, p4=3,
                star31=3, star13=3, p5r=4, p5c=4, chairr=4, chairc=4, star14=4, star41=4)
    fresh10 = load_results(out10)
    need(fresh10 and all(r.get("sha_match") == "True" for r in fresh10.values()),
         "a girth-10 regenerated CNF does not have its recorded SHA-256")
    seen10 = set()
    stack = [(a, b, v) for a, b, v in t10]
    while stack:
        a, b, v = stack.pop()
        key = norm(a, b)
        if key in seen10:
            continue
        seen10.add(key)
        need(vals10.get(key) == v, "g10 %s: recorded %s, cited %d" % (key, vals10.get(key), v))
        if key not in vals10:
            continue
        m, n = key
        E = vals10[key] + 1
        fr = fresh10.get(("468", m, n, E))
        need(fr is not None and fr["verdict"] == VERIFIED,
             "g10 %s E=%d: no fresh %s" % (key, E, VERIFIED))
        need(key in deps10 and deps10[key][1] == E, "g10 %s: no deps.csv row" % (key,))
        eargs, srcs = args10.get((m, n, E), ([], []))
        given = dict(o[2:].split("=") for o in eargs)
        need(len(srcs) == len(given), "g10 %s: args/sources count differ" % (key,))
        for s in srcs:
            mm = re.match(r"(\w+):ex\((\d+);(\d+)\)<=(\d+)(?:\{mindeg-deletion:ex\((\d+);(\d+)\)<=(\d+)\})?$", s)
            need(mm is not None, "g10 %s: unparsed source %s" % (key, s))
            if not mm:
                continue
            opt = mm.group(1)
            c, d, u = int(mm.group(2)), int(mm.group(3)), int(mm.group(4))
            need(opt in given and int(given[opt]) == E + plus[opt] - u,
                 "g10 %s: --%s value inconsistent with ex(%d,%d)<=%d" % (key, opt, c, d, u))
            if mm.group(5) is None:
                need(c + d < m + n, "g10 %s: dependency not smaller" % (key,))
                stack.append((c, d, u))
            else:
                # one-step min-degree deletion from a verified neighbour (c2,d2) of (c,d)
                c2, d2, v2 = int(mm.group(5)), int(mm.group(6)), int(mm.group(7))
                sides = {norm(c, d - 1): d, norm(c - 1, d): c}
                sz = sides.get(norm(c2, d2))
                e = v2
                while sz and (e + 1) - (e + 1) // sz <= v2:
                    e += 1
                need(sz is not None and e == u and c2 + d2 < c + d < m + n,
                     "g10 %s: derived bound ex(%d,%d)<=%d does not follow" % (key, c, d, u))
                stack.append((c2, d2, v2))
        # deps.csv must name exactly the cells used above
        cited = set(norm(int(x), int(y)) for x, y in re.findall(r"ex\((\d+),(\d+)\)", deps10.get(key, (0, 0, ""))[2]))
        used = set()
        for s in srcs:
            for x, y in re.findall(r"ex\((\d+);(\d+)\)", s):
                used.add(norm(int(x), int(y)))
        need(cited == used, "g10 %s: deps.csv and degree_bounds.csv cite different cells" % (key,))

    n8 = len([k for k in seen8])
    n10 = len(seen10)
    print("theorem cells: %d girth-8 + %d girth-10; with dependencies: %d girth-8/C4 cells, "
          "%d girth-10 cells" % (len(t8), len(t10), n8, n10))
    for p in problems[:200]:
        print("  PROBLEM:", p)
    try:
        assert ok and len(t8) == 13 and len(t10) == 24, "%d problems" % len(problems)
        result = True
    except AssertionError:
        result = False
    print("ALL 37 THEOREM CELLS AND THEIR DEPENDENCIES HAVE A RECORDED VERDICT 's VERIFIED UNSAT': %s" % result)
    return result


def main():
    opts = dict(a[2:].split("=", 1) if "=" in a else (a[2:], "1")
                for a in sys.argv[1:] if a.startswith("--"))
    pos = [a for a in sys.argv[1:] if not a.startswith("--")]
    date = opts.get("date", "2026-12-23")
    out8 = os.path.join(HERE, "regen_%s.csv" % date)
    out10 = os.path.join(G10C, "regen_%s.csv" % date)
    if "final-only" in opts:
        sys.exit(0 if final_check(out8, out10) else 1)
    if not pos:
        sys.exit(__doc__)
    cfg = dict(work=os.path.abspath(pos[0]), jobs=int(opts.get("jobs", os.environ.get("LAB_CORES", 1))),
               timeout=int(opts.get("timeout", 5400)), date=date,
               cadical=opts.get("cadical", os.environ.get("CADICAL", "cadical")),
               cake=opts.get("cake", os.environ.get("CAKE_LPR", "cake_lpr")),
               python=opts.get("python", os.environ.get("REGEN_PYTHON", sys.executable)))
    os.makedirs(cfg["work"], exist_ok=True)
    v = subprocess.run([cfg["cadical"], "--version"], capture_output=True, text=True).stdout.strip()
    print("cadical %s, jobs %d, timeout %ds" % (v, cfg["jobs"], cfg["timeout"]), flush=True)
    which = opts.get("set", "all")
    t0 = time.time()
    cells = []
    if which in ("g10", "all"):
        cells.append((g10_cells(), out10))
    if which in ("g8", "all"):
        cells.append((g8_cells(), out8))
    run_all(cfg, cells)
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    print("wall %.0fs, child CPU %.0fs (this invocation)" % (time.time() - t0, ru.ru_utime + ru.ru_stime))
    sys.exit(0 if final_check(out8, out10) else 1)


if __name__ == "__main__":
    main()
