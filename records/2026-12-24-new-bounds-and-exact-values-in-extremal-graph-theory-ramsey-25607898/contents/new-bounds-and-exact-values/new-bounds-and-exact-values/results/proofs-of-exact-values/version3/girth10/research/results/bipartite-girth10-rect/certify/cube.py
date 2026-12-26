#!/usr/bin/env python3
"""Cube-and-conquer for one cell, with the same solver/checker pipeline as run_par.py.

F = the CNF of run_par.py for the cell: encode.py m n ex+1 F <degree/pair bounds from
run.degree_bounds> (verified or one-step derived values only; the path/star options are
dropped, as in run_par.py, when F would pass 200 MB).

Cubes L_1..L_k are conjunctions of literals on the edge variables x[a][j] = a*n + j + 1.
  * cube i:  CNF  F + the unit clauses of L_i          (F_i)
  * cover:   CNF  F + the clauses  (not L_1), ..., (not L_k)
Each of these CNFs is solved by CaDiCaL 3.1.1 (-q --unsat --lrat --binary=false) and its
LRAT proof is streamed (sha256 + byte count on the way) into cake_lpr, exactly as in
run_par.py.  If cake_lpr prints 's VERIFIED UNSAT' for every F_i and for the cover CNF,
then F is unsatisfiable: a model of F satisfies some L_i (cover), hence is a model of F_i.
Only then is the cell appended to ../certified_upper.csv / aux_certified.csv, with
cnf_sha = sha256(F), proof_sha = sha256 of this cell's lines in cubes.csv, proof_bytes =
total proof bytes and solve_seconds = total solve time.  Every cube / cover run is a line
of cubes.csv (cube CNF sha256 included, so check_cnf_hashes.py can regenerate it).

Cube families (literals implied by F are added anyway; the cover check makes any choice
sound):  deg row 0 = d (row 0 is 1^d 0^(n-d) under the column lex order),
deg col 0 = c, and deg row 1 = e (given c >= 2, row 1 is 1 0^(d-1) 1^(e-1) 0...).
Usage: cube.py CADICAL CAKE_LPR WORKDIR m n --d=2,3,4,5+ [--c=2,3,4+] [--e=...]
       [--timeout=2700] [--deadline=UNIX] [--workers=2]   (WORKDIR/workers overrides live)
"""
import concurrent.futures as cf
import hashlib
import itertools
import os
import shutil
import subprocess
import sys
import threading
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run  # noqa: E402
import run_par  # noqa: E402

HERE = run.HERE
CUBES = os.path.join(HERE, "cubes.csv")
LOCK = threading.Lock()
STOP = threading.Event()


def solve_check(cad, cake, cnf, tlim):
    """Same invocation as run_par._run_cell.  Returns (status, proof_sha, bytes, verdict, t)."""
    prf = cnf[:-4] + ".lrat"
    f1, f2 = prf + ".fifo1", prf + ".fifo2"
    for fp in (f1, f2):
        if os.path.exists(fp):
            os.remove(fp)
        os.mkfifo(fp)
    heap = run.CAKE_HEAP if os.path.getsize(cnf) < (175 << 20) else 4500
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
            reason = "timeout %ds" % int(tlim)
        elif STOP.is_set():
            reason = "stopped (another cube of the cell failed)"
        elif ck.poll() is not None and p.poll() is None:
            reason = "cake_lpr exited early rc=%s" % ck.returncode
        if reason:
            p.kill()
            p.wait()
            break
    solve_s = time.time() - t0
    out = p.stdout.read().decode(errors="replace").strip()
    rc = p.returncode
    if reason:
        ck.kill()
        ck.wait()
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
    for fp in (f1, f2):
        if os.path.exists(fp):
            os.remove(fp)
    if reason or rc != 20:
        return ("%s rc=%s out=%r" % (reason or "solver result", rc, out[:120]), None, nbytes[0],
                None, solve_s)
    kl = kout.decode(errors="replace").strip().splitlines()
    verdict = kl[-1].strip() if kl else "(no output)"
    if ck.returncode != 0:
        verdict += " rc=%d" % ck.returncode
    if perr:
        verdict += " pump_error=%s" % perr[0]
    return ("ok" if verdict == "s VERIFIED UNSAT" else "bad verdict", h.hexdigest(), nbytes[0],
            verdict, solve_s)


def write_extended(base, out, extra_clauses):
    """out = base CNF + extra clauses (header clause count adjusted)."""
    with open(base, "rb") as f:
        header = f.readline().split()
        nv, nc = int(header[2]), int(header[3])
        with open(out, "wb") as g:
            g.write(b"p cnf %d %d\n" % (nv, nc + len(extra_clauses)))
            shutil.copyfileobj(f, g, 1 << 22)
            for cl in extra_clauses:
                g.write((" ".join(map(str, cl)) + " 0\n").encode())


def parse_range(s):
    """'2,3,4,5+' -> [(2,False),(3,False),(4,False),(5,True)]"""
    r = []
    for t in s.split(","):
        r.append((int(t[:-1]), True) if t.endswith("+") else (int(t), False))
    return r


def make_cubes(m, n, dr, cr, er):
    X = lambda a, j: a * n + j + 1  # noqa: E731
    cubes = []
    for (d, dplus), (c, cplus) in itertools.product(dr, cr or [(None, None)]):
        L = [X(0, d - 1)] + ([] if dplus or d >= n else [-X(0, d)])
        if c is not None:
            L += [X(c - 1, 0)] + ([] if cplus or c >= m else [-X(c, 0)])
        if er and c is not None and c >= 2 and not dplus:
            for e, eplus in er:
                # row 1 = 1 0^(d-1) 1^(e-1) 0...  (columns >= d are lex-ordered on row 1)
                LL = list(L)
                if e >= 2:
                    LL.append(X(1, d + e - 2))
                if not eplus and d + e - 1 < n:
                    LL.append(-X(1, d + e - 1))
                cubes.append(LL)
        else:
            cubes.append(L)
    return cubes


def main():
    cad, cake, work = sys.argv[1:4]
    m, n = int(sys.argv[4]), int(sys.argv[5])
    timeout, deadline, workers, dr, cr, er = 2700, None, 2, None, None, None
    test = False
    for o in sys.argv[6:]:
        k, v = o[2:].split("=", 1)
        if k == "timeout":
            timeout = int(v)
        elif k == "deadline":
            deadline = float(v)
        elif k == "workers":
            workers = int(v)
        elif k == "d":
            dr = parse_range(v)
        elif k == "c":
            cr = parse_range(v)
        elif k == "e":
            er = parse_range(v)
        elif k == "test":  # pipeline test on a verified cell: nothing is written to the repo
            global CUBES
            CUBES = v
            run.log = lambda msg: print(time.strftime("%H:%M:%S ") + msg, flush=True)
            test = True
    os.makedirs(work, exist_ok=True)
    import csv
    table = {}
    for r in csv.DictReader(open(os.path.join(run.PKG, "exact_table.csv"))):
        table[int(r["m"]), int(r["n"])] = (int(r["ex"]),
                                           r["new"].strip().lower().startswith(("yes", "new")))
    ex, isnew = table[m, n]
    E = ex + 1
    with LOCK:
        extra, srcs = run.degree_bounds(m, n, E)
    base = os.path.join(work, "base_%d_%d_%d.cnf" % (m, n, E))
    for drop in ((), run_par.DROP1, run_par.DROP1 + run_par.DROP2):
        ex_try = [a for a in extra if a[2:].split("=")[0] not in drop]
        enc = subprocess.run([sys.executable, os.path.join(HERE, "encode.py"), str(m), str(n),
                              str(E), base] + ex_try, stdout=subprocess.DEVNULL,
                             stderr=subprocess.DEVNULL, preexec_fn=run_par._cap_mem)
        if enc.returncode == 0 and os.path.getsize(base) <= run_par.MAX_CNF:
            break
    else:
        run.log("[cube] (%d,%d) NOT certified: CNF too large even without path/star options"
                % (m, n))
        return
    srcs = [s for s in srcs if s.split(":")[0] not in drop]
    extra = ex_try
    base_sha = run.sha(base)
    cubes = make_cubes(m, n, dr, cr, er)
    jobs = [("cube", L) for L in cubes] + [("cover", cubes)]
    run.log("[cube] (%d,%d) E=%d start: %d cubes + cover, base CNF %d MB sha %s bounds %s [%s]"
            % (m, n, E, len(cubes), os.path.getsize(base) >> 20, base_sha[:16],
               " ".join(extra), " ".join(srcs)))
    t_start = time.time()
    results = {}
    if os.path.exists(CUBES):  # runs already verified on this very base CNF are reused
        import csv as _csv
        for r in _csv.DictReader(open(CUBES)):
            if r["base_cnf_sha"] == base_sha and r["cake_lpr_verdict"] == "s VERIFIED UNSAT":
                for i, (kind, L) in enumerate(jobs):
                    lab = " ".join(map(str, L)) if kind == "cube" else "cover:%d" % len(L)
                    if lab == r["cube"]:
                        results[i] = ("ok", r["proof_sha"], int(r["proof_bytes"]),
                                      r["cake_lpr_verdict"], float(r["solve_seconds"]))
        if results:
            run.log("[cube] (%d,%d) reusing %d verified runs on the same base CNF from cubes.csv"
                    % (m, n, len(results)))

    def do(i):
        kind, L = jobs[i]
        if STOP.is_set():
            return
        cnf = os.path.join(work, "cube_%d_%d_%d_%d.cnf" % (m, n, E, i))
        if kind == "cube":
            write_extended(base, cnf, [[l] for l in L])
            label = " ".join(map(str, L))
        else:
            write_extended(base, cnf, [[-l for l in c] for c in L])
            label = "cover:%d" % len(L)
        csha = run.sha(cnf)
        tlim = timeout
        if deadline:
            tlim = min(tlim, max(60, deadline - time.time()))
        st, psha, nb, verdict, t = solve_check(cad, cake, cnf, tlim)
        os.remove(cnf)
        with LOCK:
            results[i] = (st, psha, nb, verdict, t)
            if st == "ok":
                with open(CUBES, "a") as f:
                    f.write("%d,%d,%d,%d,%s,%s,%s,%s,%d,%s,%.1f\n"
                            % (m, n, ex, E, base_sha, label, csha, psha, nb, verdict, t))
            run.log("[cube] (%d,%d) E=%d %s [%s]: %s t=%.1fs proof=%dB"
                    % (m, n, E, kind, label, st if st != "ok" else "cake_lpr '%s'" % verdict,
                       t, nb))
            if st != "ok":
                STOP.set()

    if not os.path.exists(CUBES):
        with open(CUBES, "w") as f:
            f.write("m,n,ex,E,base_cnf_sha,cube,cube_cnf_sha,proof_sha,proof_bytes,"
                    "cake_lpr_verdict,solve_seconds\n")
    # run the cover check first (cheap), then the cubes; a live worker count is honoured
    order = [i for i in [len(jobs) - 1] + list(range(len(cubes))) if i not in results]
    with cf.ThreadPoolExecutor(max_workers=8) as ex_:
        futs = {}
        while order or futs:
            wf = os.path.join(work, "workers")
            if os.path.exists(wf):
                try:
                    workers = int(open(wf).read().strip())
                except ValueError:
                    pass
            for f in [f for f in futs if f.done()]:
                f.result()
                del futs[f]
            if order and len(futs) < workers and not STOP.is_set():
                if run_par.free_bytes(work) < run_par.MIN_FREE or \
                        run_par.mem_available() < run_par.MIN_MEM:
                    time.sleep(5)
                    continue
                i = order.pop(0)
                futs[ex_.submit(do, i)] = i
                continue
            if STOP.is_set() and not futs:
                break
            time.sleep(1)
    os.remove(base)
    ok = len(results) == len(jobs) and all(r[0] == "ok" for r in results.values())
    if not ok:
        run.log("[cube] (%d,%d) ex=%d E=%d NOT certified: %d of %d cube/cover runs verified "
                "(%.0fs wall)" % (m, n, ex, E, sum(r[0] == "ok" for r in results.values()),
                                  len(jobs), time.time() - t_start))
        return
    if test:
        print("TEST OK: all %d runs verified" % len(jobs))
        return
    lines = [l for l in open(CUBES).read().splitlines()[1:]
             if l.startswith("%d,%d,%d,%d,%s," % (m, n, ex, E, base_sha))]
    man = hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()
    tot_b = sum(r[2] for r in results.values())
    tot_t = sum(r[4] for r in results.values())
    with LOCK:
        with open(run.OUT if isnew else run.AUX, "a") as f:
            f.write("%d,%d,%d,%s,%s,%d,%s,%.1f\n" % (m, n, ex, base_sha, man, tot_b,
                                                     "s VERIFIED UNSAT", tot_t))
        if extra:
            with open(run.DEGF, "a") as f:
                f.write("%d,%d,%d,%s,%s\n" % (m, n, E, " ".join(extra), " ".join(srcs)))
        run_par.write_deps(m, n, ex, isnew, srcs)
        run.log(("" if isnew else "[aux] ") + "(%d,%d) ex=%d E=%d UNSAT by cube-and-conquer: "
                "%d cubes + cover, all 's VERIFIED UNSAT' (cubes.csv), total solve=%.1fs "
                "proof=%dB wall=%.0fs" % (m, n, ex, E, len(cubes), tot_t, tot_b,
                                          time.time() - t_start))


if __name__ == "__main__":
    main()
