#!/usr/bin/env python3
"""Parallel driver (same pipeline as run.py, several cells at once).

For each cell of ../exact_table.csv not yet verified (smallest m+n first), encode
"girth >= 10, sides m,n, >= ex+1 edges" with the degree/pair bounds of run.degree_bounds,
solve with CaDiCaL (--unsat --lrat --binary=false), stream the LRAT proof through FIFOs
into cake_lpr (hashing it on the way), and append the result to ../certified_upper.csv
(cells marked new) or aux_certified.csv (other cells).

Dependency rule: degree/pair bounds use ONLY ex values of cells whose cake_lpr verdict is
's VERIFIED UNSAT' in ../certified_upper.csv or aux_certified.csv (run.certified()).
These are unconditional (formally checked proof of the upper bound + certificate graph for
the lower bound), so no bound rests on the Afzaly-McKay completeness claim.  A cell is
started only when every table cell it could take a bound from (m-1,n), (m,n-1),
(m-1,n-1), (m-2,n), (m,n-2) is resolved (verified, or failed / timed out), so each cell
gets the strongest bounds that the run can supply.  The bounds used and the cells they
come from are written to degree_bounds.csv (encoder arguments) and deps.csv.

Usage: python3 run_par.py CADICAL CAKE_LPR WORKDIR --deadline=UNIX [--timeout=1800]
       [--workers=3]   (the file WORKDIR/workers, if present, overrides --workers live)
       [--cells=m,n;m,n;...]  attempt only these cells, in this order (scheduling only;
                              cells not listed count as resolved for the wait rule)
       [--failed=m,n;...]     cells to treat as already resolved (scheduling only)
"""
import csv
import hashlib
import os
import shutil
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run  # noqa: E402

HERE, PKG = run.HERE, run.PKG
DEPS = os.path.join(HERE, "deps.csv")
MIN_FREE = 6_500_000_000
MAX_CNF = 200 << 20
DROP1 = ("p4", "p5r", "p5c", "chairr", "chairc", "star14", "star41")
DROP2 = ("star13", "star31")
LOCK = threading.Lock()


def key(a, b):
    return (min(a, b), max(a, b))


def dep_cells(m, n):
    return [key(m - 1, n), key(m, n - 1), key(m - 1, n - 1), key(m - 2, n), key(m, n - 2)]


def where_certified():
    d = {}
    for path, name in ((run.OUT, "certified_upper.csv"), (run.AUX, "aux_certified.csv")):
        if os.path.exists(path):
            for r in csv.DictReader(open(path)):
                if r["cake_lpr_verdict"].strip() == "s VERIFIED UNSAT":
                    d[int(r["m"]), int(r["n"])] = name
    return d


def write_deps(m, n, ex, isnew, srcs):
    """srcs like 'rowmin:ex(13;16)<=36'."""
    wc = where_certified()
    parts = []
    for s in srcs:
        opt, rest = s.split(":", 1)
        if "{" in rest:  # derived bound: ex(a;b)<=u{mindeg-deletion:ex(c;d)<=v}
            main, how = rest[:-1].split("{", 1)
            c, d = map(int, how[how.index("ex(") + 3:how.index(")")].split(";"))
            parts.append("%s %s [derived: min-degree vertex deletion from %s, %s]"
                         % (opt, main.replace(";", ","), how.split(":", 1)[1].replace(";", ","),
                            wc[(c, d)]))
            continue
        a, b = map(int, rest[3:rest.index(")")].split(";"))
        parts.append("%s %s [%s]" % (opt, rest.replace(";", ","), wc[(a, b)]))
    new = not os.path.exists(DEPS)
    with open(DEPS, "a") as f:
        if new:
            f.write("m,n,ex,E,file,dependencies\n")
        csv.writer(f, lineterminator="\n").writerow(
            [m, n, ex, ex + 1, "certified_upper.csv" if isnew else "aux_certified.csv",
             "; ".join(parts) if parts else "none"])


def free_bytes(path):
    return shutil.disk_usage(path).free


def _cap_mem():
    import resource
    resource.setrlimit(resource.RLIMIT_AS, (3 << 30, 3 << 30))


def run_cell(cad, cake, work, m, n, ex, isnew, tlim, extra, srcs, timeout):
    try:
        return _run_cell(cad, cake, work, m, n, ex, isnew, tlim, extra, srcs, timeout)
    except Exception as e:  # never fail silently
        with LOCK:
            run.log("(%d,%d) ex=%d E=%d NOT certified: driver error %r" % (m, n, ex, ex + 1, e))
        STATUS[m, n] = "error"
        return False


def _run_cell(cad, cake, work, m, n, ex, isnew, tlim, extra, srcs, timeout):
    cnf = os.path.join(work, "g10_%d_%d_%d.cnf" % (m, n, ex + 1))
    prf = cnf[:-4] + ".lrat"
    # Path/star options with weak thresholds can blow the CNF up (hundreds of MB), which
    # cake_lpr cannot load in its heap.  Dropping options only removes constraints, so it
    # is always sound; the options actually used are the ones recorded.
    for drop in ((), DROP1, DROP1 + DROP2):
        ex_try = [a for a in extra if a[2:].split("=")[0] not in drop]
        # the encoder gets a 3 GB address-space cap so that a huge encoding fails by itself
        # instead of triggering the OOM killer; a failed encoding counts as "too large"
        enc = subprocess.run([sys.executable, os.path.join(HERE, "encode.py"), str(m), str(n),
                              str(ex + 1), cnf] + ex_try, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, preexec_fn=_cap_mem)
        if enc.returncode != 0:
            with open(cnf, "w"):
                pass
            os.truncate(cnf, MAX_CNF + 1)  # sparse marker: treat as too large
        if os.path.getsize(cnf) <= MAX_CNF:
            break
        with LOCK:
            run.log("(%d,%d) CNF %s > %d MB; re-encoding without %s"
                    % (m, n, ("%d MB" % (os.path.getsize(cnf) >> 20)) if enc.returncode == 0
                       else "encoder hit its 3 GB memory cap", MAX_CNF >> 20,
                       "/".join(DROP1 if not drop else DROP1 + DROP2)))
    if os.path.getsize(cnf) > MAX_CNF:
        with LOCK:
            run.log("(%d,%d) ex=%d E=%d NOT certified: CNF still %d MB (> %d MB) bounds=[%s]"
                    % (m, n, ex, ex + 1, os.path.getsize(cnf) >> 20, MAX_CNF >> 20,
                       " ".join(ex_try)))
        os.remove(cnf)
        STATUS[m, n] = "timeout"
        return False
    srcs = [s for s in srcs if s.split(":")[0] not in drop]
    extra = ex_try
    cnf_sha = run.sha(cnf)
    f1, f2 = prf + ".fifo1", prf + ".fifo2"
    for fp in (f1, f2):
        if os.path.exists(fp):
            os.remove(fp)
        os.mkfifo(fp)
    heap = run.CAKE_HEAP if os.path.getsize(cnf) < (175 << 20) else 4500  # MiB
    ck = subprocess.Popen([cake, "--CML_HEAP_SIZE=%d" % heap, cnf, f2],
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
        except Exception as e:
            perr.append(repr(e))

    th = threading.Thread(target=pump, daemon=True)
    th.start()
    reason = None
    while p.poll() is None:
        time.sleep(0.5)
        if time.time() - t0 > tlim:
            reason = ("timeout %ds" if tlim >= timeout else "deadline cut %ds") % int(tlim)
            p.kill()
            p.wait()
            break
        if ck.poll() is not None and p.poll() is None:
            # cake_lpr exited while the solver still runs (e.g. heap too small for a large
            # CNF): no certificate is possible, so stop the solver instead of waiting.
            reason = "cake_lpr exited early rc=%s" % ck.returncode
            p.kill()
            p.wait()
            break
    solve_s = time.time() - t0
    out = p.stdout.read().decode(errors="replace").strip()
    rc = p.returncode
    if reason:
        ck.kill()
        ck.wait()
        # unblock the pump if it waits to open fifo2 (no reader left) and let it drain
        try:
            fd = os.open(f2, os.O_RDONLY | os.O_NONBLOCK)
            th.join(timeout=30)
            os.close(fd)
        except OSError:
            pass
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
    os.remove(cnf)
    if reason or rc != 20:
        with LOCK:
            run.log("(%d,%d) ex=%d E=%d NOT certified: %s rc=%s out=%r t=%.0fs bounds=[%s]"
                    % (m, n, ex, ex + 1, reason or "solver result", rc, out[:200], solve_s,
                       " ".join(extra)))
        STATUS[m, n] = "timeout" if reason else "error"
        return False
    kl = kout.decode(errors="replace").strip().splitlines()
    verdict = kl[-1].strip() if kl else "(no output)"
    if ck.returncode != 0:
        verdict += " rc=%d" % ck.returncode
    if perr:
        verdict += " pump_error=%s" % perr[0]
    with LOCK:
        with open(run.OUT if isnew else run.AUX, "a") as f:
            f.write("%d,%d,%d,%s,%s,%d,%s,%.1f\n" % (m, n, ex, cnf_sha, h.hexdigest(), nbytes[0],
                                                     verdict, solve_s))
        if extra:
            with open(run.DEGF, "a") as f:
                f.write("%d,%d,%d,%s,%s\n" % (m, n, ex + 1, " ".join(extra), " ".join(srcs)))
        if verdict == "s VERIFIED UNSAT":
            write_deps(m, n, ex, isnew, srcs)
        run.log(("" if isnew else "[aux] ") + "(%d,%d) ex=%d E=%d UNSAT solve=%.1fs proof=%dB "
                "cake_lpr='%s' check_after_solve=%.1fs" % (m, n, ex, ex + 1, solve_s, nbytes[0],
                                                           verdict, check_s))
    STATUS[m, n] = "ok" if verdict == "s VERIFIED UNSAT" else "error"
    return verdict == "s VERIFIED UNSAT"


def ext_failed(k, t_start):
    """True if run_log.txt has a 'NOT certified' line for cell k written after t_start."""
    pre = "(%d,%d) ex=" % k
    with open(run.LOG) as f:
        for line in f:
            if line[:19] >= t_start and pre in line and "NOT certified" in line:
                return True
    return False


def mem_available():
    with open("/proc/meminfo") as f:
        for line in f:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1]) * 1024
    return 0


STATUS = {}
MIN_MEM = 3_500_000_000  # cake_lpr needs ~2.6 GB


def main():
    cad, cake, work = sys.argv[1:4]
    timeout, deadline, workers = 1800, None, 3
    external, extpid = set(), None
    only, prefailed = None, set()
    for o in sys.argv[4:]:
        k, v = o[2:].split("=", 1)
        if k == "timeout":
            timeout = int(v)
        elif k == "deadline":
            deadline = float(v)
        elif k == "workers":
            workers = int(v)
        elif k == "external":  # cells being solved by another (older) driver process
            external = {tuple(map(int, c.split(","))) for c in v.split(";")}
        elif k == "extpid":
            extpid = int(v)
        elif k == "cells":  # scheduling only: attempt just these cells, in this order
            only = [tuple(map(int, c.split(","))) for c in v.split(";")]
        elif k == "failed":  # scheduling only: cells already resolved (timed out earlier)
            prefailed = {tuple(map(int, c.split(","))) for c in v.split(";")}
    os.makedirs(work, exist_ok=True)
    table = {}
    with open(os.path.join(PKG, "exact_table.csv")) as f:
        for r in csv.DictReader(f):
            isnew = r["new"].strip().lower().startswith(("yes", "new"))
            table[int(r["m"]), int(r["n"])] = (int(r["ex"]), isnew)
    with LOCK:
        done = set(run.certified())
    n_done0 = len(done)
    failed = set(prefailed)
    retried = set()
    t_start = time.strftime("%Y-%m-%d %H:%M:%S")
    external -= done
    pending = sorted((k for k in table if k not in done and k not in external),
                     key=lambda k: (sum(k), k))
    if only is not None:
        # cells not attempted in this run count as resolved (unverified) for the wait rule
        failed |= {k for k in pending if k not in only}
        pending = [k for k in only if k in pending]
    running = {}
    run.log("run_par start: %d cells pending, timeout %ds, deadline %s"
            % (len(pending), timeout, time.strftime("%H:%M:%S", time.gmtime(deadline))))
    while pending or running or external:
        for k in list(external):  # resolved when verified, or when the other driver exits
            with LOCK:
                if k in run.certified():
                    done.add(k)
                    external.discard(k)
                elif (extpid is None or not os.path.exists("/proc/%d" % extpid)
                      or ext_failed(k, t_start)):
                    failed.add(k)
                    external.discard(k)
        for k, t in list(running.items()):
            if not t.is_alive():
                del running[k]
                with LOCK:
                    if k in run.certified():
                        done.add(k)
                    elif STATUS.get(k) == "error" and k not in retried:
                        retried.add(k)  # e.g. cake_lpr killed by the OOM killer: retry once
                        run.log("(%d,%d) requeued after error" % k)
                        pending.insert(0, k)
                        if only is None:
                            pending.sort(key=lambda c: (sum(c), c))
                    else:
                        failed.add(k)
        wf = os.path.join(work, "workers")
        if os.path.exists(wf):
            try:
                workers = int(open(wf).read().strip())
            except ValueError:
                pass
        stop = deadline and time.time() > deadline - 120
        if stop and pending:
            run.log("deadline reached; not starting %d pending cells (next: %s)"
                    % (len(pending), pending[0]))
            pending = []
        if len(running) < workers and pending:
            if free_bytes(work) < MIN_FREE or mem_available() < MIN_MEM:
                time.sleep(5)
                continue
            # Ready cells; cells with neither a rowmin nor a colmin source in the table
            # ("weak": (m-1,n) and (m,n-1) both off-table) only fill otherwise idle slots.
            def weak(c):
                return key(c[0] - 1, c[1]) not in table and key(c[0], c[1] - 1) not in table
            order = (list(pending) if only is not None
                     else sorted(pending, key=lambda c: (weak(c), sum(c), c)))
            for k in order:
                deps = [d for d in dep_cells(*k) if d in table]
                if all(d in done or d in failed for d in deps):
                    pending.remove(k)
                    m, n = k
                    ex, isnew = table[k]
                    with LOCK:
                        extra, srcs = run.degree_bounds(m, n, ex + 1)
                        run.log("(%d,%d) E=%d start bounds %s [%s]"
                                % (m, n, ex + 1, " ".join(extra) or "-", " ".join(srcs)))
                    tlim = timeout
                    if deadline:
                        tlim = min(tlim, max(60, deadline - time.time()))
                    t = threading.Thread(target=run_cell, args=(cad, cake, work, m, n, ex, isnew,
                                                                tlim, extra, srcs, timeout))
                    t.start()
                    running[k] = t
                    break
            else:
                time.sleep(1)
            continue
        time.sleep(1)
    run.log("run_par end: %d verified this run, %d not certified: %s"
            % (len(done) - n_done0, len(failed), " ".join("(%d,%d)" % k for k in sorted(failed))))


if __name__ == "__main__":
    main()
