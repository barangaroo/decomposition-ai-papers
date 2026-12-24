#!/usr/bin/env python3
"""Run one cell: encode (m,n,k) with encode.py, solve with CaDiCaL writing an
LRAT proof, and check:
  SAT   -> model checked by check_model.py (independent BFS girth check)
  UNSAT -> LRAT proof checked by cake_lpr (formally verified checker)
Big files are deleted afterwards; a one-line JSON result goes to stdout.

Usage: run_cell.py m n k workdir [--timeout 1200] [--maxproof BYTES] [--sb ...]
Tool paths come from env CADICAL and CAKE_LPR."""
import argparse, hashlib, json, os, shutil, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.environ.get("CADICAL", "cadical")
CAKE = os.environ.get("CAKE_LPR", "cake_lpr")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for b in iter(lambda: f.read(1 << 22), b""):
            h.update(b)
    return h.hexdigest()


def file_solve(a, cnf, prf, out, res):
    cmd = [CADICAL, "-q"]
    if not a.noproof:
        cmd += ["--lrat", "--binary=false", cnf, prf]
    else:
        cmd += [cnf]
    t0 = time.time()
    with open(out, "w") as fo:
        p = subprocess.Popen(cmd, stdout=fo, stderr=subprocess.STDOUT)
        status = None
        while True:
            try:
                rc = p.wait(timeout=5)
                break
            except subprocess.TimeoutExpired:
                if time.time() - t0 > a.timeout:
                    p.kill(); p.wait(); status = "TIMEOUT"; break
                if not a.noproof and os.path.exists(prf) and os.path.getsize(prf) > a.maxproof:
                    p.kill(); p.wait(); status = "PROOF_TOO_LARGE"; break
                if not a.noproof and shutil.disk_usage(a.work).free < a.minfree:
                    p.kill(); p.wait(); status = "DISK_GUARD"; break
    res["solve_seconds"] = round(time.time() - t0, 1)
    if status is None:
        status = {10: "SAT", 20: "UNSAT"}.get(rc, "RC%d" % rc)
    res["status"] = status
    if status == "SAT":
        r = subprocess.run([sys.executable, os.path.join(HERE, "check_model.py"), str(a.m), str(a.n),
                            str(a.k), out], capture_output=True, text=True)
        res["model_check"] = r.stdout.strip().replace("\n", "; ")
    elif status == "UNSAT" and not a.noproof:
        res["proof_sha"] = sha(prf)
        res["proof_bytes"] = os.path.getsize(prf)
        t1 = time.time()
        r = subprocess.run([CAKE, "--CML_HEAP_SIZE=%d" % a.cake_heap, "--CML_STACK_SIZE=%d" % a.cake_stack, cnf, prf], capture_output=True, text=True)
        res["check_seconds"] = round(time.time() - t1, 1)
        res["cake_lpr"] = (r.stdout.strip().splitlines() or [""])[-1] + ("" if r.returncode == 0 else " rc=%d" % r.returncode)
        if r.stderr.strip():
            res["cake_lpr_stderr"] = r.stderr.strip()[-300:]


def stream_solve(a, cnf, prf, out, res):
    """Like file_solve, but the LRAT proof never touches the disk: CaDiCaL writes
    it into a FIFO, this process reads it, updates sha256 and the byte count, and
    feeds it to cake_lpr through a second FIFO.  cake_lpr checks the very byte
    stream that is hashed."""
    import threading
    f1, f2 = prf + ".fifo1", prf + ".fifo2"
    for f in (f1, f2):
        if os.path.exists(f):
            os.remove(f)
        os.mkfifo(f)
    ck_out = open(out + ".cake", "w")
    ck = subprocess.Popen([CAKE, "--CML_HEAP_SIZE=%d" % a.cake_heap, "--CML_STACK_SIZE=%d" % a.cake_stack, cnf, f2], stdout=ck_out, stderr=subprocess.STDOUT)
    fo = open(out, "w")
    t0 = time.time()
    p = subprocess.Popen([CADICAL, "-q", "--lrat", "--binary=false", cnf, f1], stdout=fo,
                         stderr=subprocess.STDOUT)
    h = hashlib.sha256(); nbytes = [0]; err = []
    def pump():
        try:
            with open(f1, "rb") as src, open(f2, "wb") as dst:
                while True:
                    b = src.read(1 << 20)
                    if not b:
                        break
                    h.update(b); nbytes[0] += len(b)
                    dst.write(b)
        except Exception as e:  # e.g. cake_lpr exits early -> broken pipe
            err.append(repr(e))
    th = threading.Thread(target=pump, daemon=True); th.start()
    status = None
    while True:
        try:
            rc = p.wait(timeout=5)
            break
        except subprocess.TimeoutExpired:
            if time.time() - t0 > a.timeout:
                p.kill(); p.wait(); status = "TIMEOUT"; break
    res["solve_seconds"] = round(time.time() - t0, 1)
    fo.close()
    if status is None:
        status = {10: "SAT", 20: "UNSAT"}.get(rc, "RC%d" % rc)
    res["status"] = status
    th.join(timeout=3600)
    try:
        crc = ck.wait(timeout=3600)
    except subprocess.TimeoutExpired:
        ck.kill(); crc = ck.wait()
    ck_out.close()
    res["check_seconds"] = round(time.time() - t0 - res["solve_seconds"], 1)
    if status == "SAT":
        r = subprocess.run([sys.executable, os.path.join(HERE, "check_model.py"), str(a.m), str(a.n),
                            str(a.k), out], capture_output=True, text=True)
        res["model_check"] = r.stdout.strip().replace("\n", "; ")
    elif status != "UNSAT":
        res["cake_tail"] = open(out + ".cake").read()[-300:]
    if status == "UNSAT":
        res["proof_sha"] = h.hexdigest()
        res["proof_bytes"] = nbytes[0]
        lines = open(out + ".cake").read().strip().splitlines()
        res["cake_lpr"] = (lines[-1] if lines else "") + ("" if crc == 0 else " rc=%d" % crc)
        if crc != 0 or not res["cake_lpr"].startswith("s VERIFIED UNSAT"):
            res["cake_tail"] = " | ".join(lines[-3:])
        if err:
            res["pump_error"] = err[0]
    for f in (f1, f2, out + ".cake"):
        if os.path.exists(f):
            os.remove(f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("m", type=int); ap.add_argument("n", type=int); ap.add_argument("k", type=int)
    ap.add_argument("work")
    ap.add_argument("--timeout", type=int, default=1200)
    ap.add_argument("--maxproof", type=int, default=3 * 10**9)
    ap.add_argument("--minfree", type=int, default=int(6.3 * 10**9),
                    help="kill the solver if free disk drops below this")
    ap.add_argument("--sb", default="doublelex")
    ap.add_argument("--card", default="totalizer")
    ap.add_argument("--noproof", action="store_true")
    ap.add_argument("--rowmin", type=int, default=0)
    ap.add_argument("--colmin", type=int, default=0)
    ap.add_argument("--cake_heap", type=int, default=1500, help="cake_lpr heap MiB (memory is shared)")
    ap.add_argument("--cake_stack", type=int, default=300)
    ap.add_argument("--stream", action="store_true", help="pipe the proof to cake_lpr via FIFOs (no proof file on disk)")
    a = ap.parse_args()
    os.makedirs(a.work, exist_ok=True)
    tag = "m%d_n%d_k%d" % (a.m, a.n, a.k)
    cnf = os.path.join(a.work, tag + ".cnf")
    prf = os.path.join(a.work, tag + ".lrat")
    out = os.path.join(a.work, tag + ".out")
    subprocess.run([sys.executable, os.path.join(HERE, "encode.py"), str(a.m), str(a.n), str(a.k),
                    "-o", cnf, "--sb", a.sb, "--card", a.card,
                    "--rowmin", str(a.rowmin), "--colmin", str(a.colmin)], check=True)
    res = dict(m=a.m, n=a.n, k=a.k, sb=a.sb, card=a.card, cnf_sha=sha(cnf))
    if a.rowmin or a.colmin:
        res.update(rowmin=a.rowmin, colmin=a.colmin)
    if a.stream and not a.noproof:
        stream_solve(a, cnf, prf, out, res)
    else:
        file_solve(a, cnf, prf, out, res)
    for f in (cnf, prf, out):
        if os.path.exists(f):
            os.remove(f)
    print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main()
