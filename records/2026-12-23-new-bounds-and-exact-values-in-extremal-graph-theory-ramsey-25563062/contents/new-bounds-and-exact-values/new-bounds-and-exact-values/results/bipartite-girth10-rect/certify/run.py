#!/usr/bin/env python3
"""Driver: for each 'new' row of ../exact_table.csv (increasing m+n), encode ex+1, solve with
CaDiCaL (--unsat --lrat --binary=false), stream the LRAT proof through FIFOs into cake_lpr
(hashing it on the way), append to ../certified_upper.csv, and delete the CNF.  Timeouts / failures go to run_log.txt.

All table cells are processed in order of m+n (--all=0: only 'new' ones). Cells not marked
'new' are certified only to supply degree bounds (see encode.py) and go to aux_certified.csv.
Degree bounds use only cells already proved here.
Usage: python3 run.py CADICAL CAKE_LPR WORKDIR [--timeout=1200] [--deadline=UNIX] [--only=m,n] [--all=0|1]
"""
import csv
import hashlib
import os
import shutil
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
OUT = os.path.join(PKG, "certified_upper.csv")
LOG = os.path.join(HERE, "run_log.txt")
DEGF = os.path.join(HERE, "degree_bounds.csv")
USE_DEG = True
AUX = os.path.join(HERE, "aux_certified.csv")  # non-new table cells, certified to supply bounds
ALL = True
MAX_PROOF = 4_500_000_000  # bytes
MIN_FREE = 6_500_000_000   # bytes
CAKE_HEAP = 2500           # MiB


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 22)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def log(msg):
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + msg
    print(line, flush=True)
    with open(LOG, "a") as f:
        f.write(line + "\n")


def certified():
    """Proved upper bounds: (m,n) -> ex from ../certified_upper.csv and aux_certified.csv
    (rows with cake_lpr verdict 's VERIFIED UNSAT' only)."""
    d = {}
    for path in (OUT, AUX):
        if os.path.exists(path):
            with open(path) as f:
                for r in csv.DictReader(f):
                    if r["cake_lpr_verdict"].strip() == "s VERIFIED UNSAT":
                        d[int(r["m"]), int(r["n"])] = int(r["ex"])
    return d


def degree_bounds(m, n, E):
    """Encoder options derived from certified values only (see encode.py docstring):
    rowmin = E - ex(m-1,n), colmin = E - ex(m,n-1), edgesum = E + 1 - ex(m-1,n-1),
    rowpair = E - ex(m-2,n), colpair = E - ex(m,n-2), rcr = E + 2 - ex(m-2,n-1),
    crc = E + 2 - ex(m-1,n-2), p4 = E + 3 - ex(m-2,n-2), star31 = E + 3 - ex(m-3,n-1),
    star13 = E + 3 - ex(m-1,n-3), and the five-vertex trees p5r/chairc = E + 4 - ex(m-3,n-2),
    p5c/chairr = E + 4 - ex(m-2,n-3), star14 = E + 4 - ex(m-1,n-4),
    star41 = E + 4 - ex(m-4,n-1).  Returns (args, sources)."""
    cert = certified()
    key = lambda a, b: (min(a, b), max(a, b))
    args, src = [], []
    der = {}
    for mm, nn in ((m - 1, n), (m, n - 1), (m - 1, n - 1), (m - 2, n), (m, n - 2), (m - 2, n - 1),
                   (m - 1, n - 2), (m - 2, n - 2), (m - 3, n - 1), (m - 1, n - 3), (m - 3, n - 2),
                   (m - 2, n - 3), (m - 1, n - 4), (m - 4, n - 1)):
        k = key(mm, nn)
        if k not in cert and min(k) >= 1:
            d = derived(k, cert)
            if d:
                der[k] = d
    for opt, (mm, nn), plus in (("rowmin", (m - 1, n), 0), ("colmin", (m, n - 1), 0),
                                ("edgesum", (m - 1, n - 1), 1), ("rowpair", (m - 2, n), 0),
                                ("colpair", (m, n - 2), 0), ("rcr", (m - 2, n - 1), 2),
                                ("crc", (m - 1, n - 2), 2), ("p4", (m - 2, n - 2), 3),
                                ("star31", (m - 3, n - 1), 3), ("star13", (m - 1, n - 3), 3),
                                ("p5r", (m - 3, n - 2), 4), ("p5c", (m - 2, n - 3), 4),
                                ("chairr", (m - 2, n - 3), 4), ("chairc", (m - 3, n - 2), 4),
                                ("star14", (m - 1, n - 4), 4), ("star41", (m - 4, n - 1), 4)):
        k = key(mm, nn)
        if k in cert:
            v = E + plus - cert[k]
            if v > 0:
                args.append("--%s=%d" % (opt, v))
                src.append("%s:ex(%d;%d)<=%d" % (opt, k[0], k[1], cert[k]))
        elif k in der:
            ub, (a, b) = der[k]
            v = E + plus - ub
            if v > 0:
                args.append("--%s=%d" % (opt, v))
                src.append("%s:ex(%d;%d)<=%d{mindeg-deletion:ex(%d;%d)<=%d}"
                           % (opt, k[0], k[1], ub, a, b, cert[a, b]))
    return args, src


def derived(k, cert):
    """Upper bound for a cell k=(a,b) that is NOT verified itself, derived from ONE verified
    neighbour by deleting a vertex of minimum degree (elementary, no Afzaly-McKay input):
    a girth>=10 graph with sides a,b and e edges has a side-b vertex of degree <= floor(e/b);
    deleting it leaves a girth>=10 (a,b-1) graph with >= e - floor(e/b) edges, so
    e - floor(e/b) <= ex(a,b-1).  Same with the side of size a and ex(a-1,b).
    e - floor(e/s) is nondecreasing in e, so ex(a,b) <= max{e : e - floor(e/s) <= U}.
    Returns (ub, source_cell) for the best such bound, or None."""
    a, b = k
    best = None
    for s, nb in ((b, (a, b - 1)), (a, (a - 1, b))):
        nb = (min(nb), max(nb))
        if s < 1 or min(nb) < 1 or nb not in cert:
            continue
        U = cert[nb]
        e = U
        while (e + 1) - (e + 1) // s <= U:
            e += 1
        if best is None or e < best[0]:
            best = (e, nb)
    return best


def done_cells():
    return set(certified())


def main():
    cad, cake, work = sys.argv[1:4]
    timeout, deadline, only = 1200, None, None
    for o in sys.argv[4:]:
        k, v = o[2:].split("=", 1)
        if k == "timeout":
            timeout = int(v)
        elif k == "deadline":
            deadline = float(v)
        elif k == "all":
            global ALL
            ALL = v == "1"
        elif k == "only":
            only = tuple(map(int, v.split(",")))
    os.makedirs(work, exist_ok=True)
    rows = []
    with open(os.path.join(PKG, "exact_table.csv")) as f:
        for r in csv.DictReader(f):
            isnew = r["new"].strip().lower().startswith(("yes", "new"))
            if isnew or ALL:
                rows.append((int(r["m"]) + int(r["n"]), int(r["m"]), int(r["n"]), int(r["ex"]),
                             isnew))
    rows.sort()
    if not os.path.exists(OUT):
        with open(OUT, "w") as f:
            f.write("m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds\n")
    done = done_cells()
    if not os.path.exists(AUX):
        with open(AUX, "w") as f:
            f.write("m,n,ex,cnf_sha,proof_sha,proof_bytes,cake_lpr_verdict,solve_seconds\n")
    for N, m, n, ex, isnew in rows:
        if only and (m, n) != only:
            continue
        if (m, n) in done:
            continue
        if deadline and time.time() > deadline:
            log("deadline reached; stopping before (%d,%d)" % (m, n))
            break
        cnf = os.path.join(work, "g10_%d_%d_%d.cnf" % (m, n, ex + 1))
        prf = cnf[:-4] + ".lrat"
        extra, srcs = degree_bounds(m, n, ex + 1) if USE_DEG else ([], [])
        subprocess.run([sys.executable, os.path.join(HERE, "encode.py"), str(m), str(n),
                        str(ex + 1), cnf] + extra, check=True, stdout=subprocess.DEVNULL)
        if extra:
            log("(%d,%d) E=%d bounds %s [%s]" % (m, n, ex + 1, " ".join(extra), " ".join(srcs)))
        cnf_sha = sha(cnf)
        tlim = timeout
        if deadline:
            tlim = min(tlim, max(60, deadline - time.time()))
        # Stream the LRAT proof: cadical -> fifo1 -> (this process: sha256, byte count)
        # -> fifo2 -> cake_lpr.  cake_lpr checks exactly the byte stream that is hashed;
        # the proof never touches the disk.
        f1, f2 = prf + ".fifo1", prf + ".fifo2"
        for fp in (f1, f2):
            if os.path.exists(fp):
                os.remove(fp)
            os.mkfifo(fp)
        ck = subprocess.Popen([cake, "--CML_HEAP_SIZE=%d" % CAKE_HEAP, cnf, f2],
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        t0 = time.time()
        p = subprocess.Popen([cad, "-q", "--unsat", "--lrat", "--binary=false", cnf, f1],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        h = hashlib.sha256()
        nbytes = [0]
        perr = []

        def pump():
            try:
                with open(f1, "rb") as src, open(f2, "wb") as dst:
                    while True:
                        b = src.read(1 << 20)
                        if not b:
                            break
                        h.update(b)
                        nbytes[0] += len(b)
                        dst.write(b)
            except Exception as e:  # cake_lpr exited early, etc.
                perr.append(repr(e))

        th = threading.Thread(target=pump, daemon=True)
        th.start()
        reason = None
        while p.poll() is None:
            time.sleep(0.5)
            if time.time() - t0 > tlim:
                reason = "timeout %ds" % int(tlim)
                p.kill()
                p.wait()
                break
        solve_s = time.time() - t0
        out = p.stdout.read().decode(errors="replace").strip()
        rc = p.returncode
        th.join(timeout=7200)
        try:
            kout = ck.communicate(timeout=7200)[0]
        except subprocess.TimeoutExpired:
            ck.kill()
            kout = ck.communicate()[0]
        check_s = time.time() - t0 - solve_s
        for fp in (f1, f2):
            if os.path.exists(fp):
                os.remove(fp)
        if reason or rc != 20:
            log("(%d,%d) ex=%d E=%d NOT certified: %s rc=%s out=%r t=%.0fs"
                % (m, n, ex, ex + 1, reason or "solver result", rc, out[:200], solve_s))
            os.remove(cnf)
            continue
        kl = kout.decode(errors="replace").strip().splitlines()
        verdict = kl[-1].strip() if kl else "(no output)"
        if ck.returncode != 0:
            verdict += " rc=%d" % ck.returncode
        if perr:
            verdict += " pump_error=%s" % perr[0]
        psz = nbytes[0]
        psha = h.hexdigest()
        with open(OUT if isnew else AUX, "a") as f:
            f.write("%d,%d,%d,%s,%s,%d,%s,%.1f\n" % (m, n, ex, cnf_sha, psha, psz, verdict, solve_s))
        if extra:
            new = not os.path.exists(DEGF)
            with open(DEGF, "a") as f:
                if new:
                    f.write("m,n,E,encode_args,derived_from\n")
                f.write("%d,%d,%d,%s,%s\n" % (m, n, ex + 1, " ".join(extra), " ".join(srcs)))
        log(("" if isnew else "[aux] ") + "(%d,%d) ex=%d E=%d UNSAT solve=%.1fs proof=%dB cake_lpr='%s' check_after_solve=%.1fs"
            % (m, n, ex, ex + 1, solve_s, psz, verdict, check_s))
        os.remove(cnf)


if __name__ == "__main__":
    main()
