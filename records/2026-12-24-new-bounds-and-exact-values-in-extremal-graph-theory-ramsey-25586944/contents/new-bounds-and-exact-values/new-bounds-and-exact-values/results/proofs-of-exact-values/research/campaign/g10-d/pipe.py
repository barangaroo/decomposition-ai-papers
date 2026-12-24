"""Solve one CNF with CaDiCaL and check the LRAT proof with cake_lpr; the proof is streamed and hashed."""
import hashlib, os, subprocess, threading, time
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../..'))
CAD = ROOT + '/research/f42-work/bin/cadical'; CAKE = ROOT + '/research/f42-work/bin/cake_lpr'


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


def solve_check(cnf, tl, sopts=(), heap=600):
    """returns (status, proof_sha, bytes, seconds); status is cake_lpr's last line, or TIMEOUT / SAT."""
    f1, f2 = cnf + '.f1', cnf + '.f2'
    for f in (f1, f2):
        if os.path.exists(f): os.remove(f)
        os.mkfifo(f)
    t0 = time.time()
    ck = subprocess.Popen([CAKE, '--CML_HEAP_SIZE=%d' % heap, cnf, f2], stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    p = subprocess.Popen([CAD, '-q', '-n', '--lrat', '--binary=false', '-t', str(int(tl))] + list(sopts) + [cnf, f1],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    h = hashlib.sha256(); nb = [0]; err = []

    def pump():
        try:
            with open(f1, 'rb') as s, open(f2, 'wb') as d:
                for b in iter(lambda: s.read(1 << 20), b''):
                    h.update(b); nb[0] += len(b); d.write(b)
        except Exception as e: err.append(repr(e)); p.kill()
    th = threading.Thread(target=pump, daemon=True); th.start()
    out = p.communicate()[0].decode(errors='replace')
    if p.returncode != 20:
        ck.kill(); ck.communicate(); th.join(10)
        st = 'SAT' if p.returncode == 10 else 'TIMEOUT rc=%s %s' % (p.returncode, ' '.join(err))
    else:
        th.join(); ko = ck.communicate()[0].decode(errors='replace').strip().splitlines()
        st = ko[-1].strip() if ko else '(no output)'
        if ck.returncode != 0 or err: st += ' rc=%s %s' % (ck.returncode, ' '.join(err))
    for f in (f1, f2): os.remove(f)
    return st, h.hexdigest(), nb[0], round(time.time() - t0, 1)
