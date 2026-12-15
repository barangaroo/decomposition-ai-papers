#!/usr/bin/env python3
"""Run both verifiers on every certificate and assert the stated exact values.

For each certificate this runs
  gate_verify_par.py      (checks the Gram identity with L_{n,m}(c), Lemmas 1 and 2, Theta enclosure)
  verify_delaunay_2_par.py (separately written Delaunay / empty-sphere / homology verifier)
requires exit code 0 from both, parses the exact covering radius mu^2, det G, lambda_1^2 and
kissing number that each prints, and asserts that they equal the values stated in the paper.
Exit code 0 only if everything matches.

Usage (from the archive root, after `gunzip -k certs/*.gz`):
  python3 -I verify/run_all.py [WORKERS] [n ...]     e.g.  python3 -I verify/run_all.py 4 16 19
"""
import os, re, subprocess, sys, time
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
STATED = {
    16: dict(cert='d16_theta_L16_6_c4_5_S16_orbit_cert.json', fam=('16', '6', '4/5'),
             R2=F(23, 15), det=F(23, 60), l1=F(9, 5), kiss=32),
    18: dict(cert='d18_theta_L18_7_c5_4_S18_orbit_cert.json', fam=('18', '7', '5/4'),
             R2=F(1042817071, 610276576), det=F(47, 98), l1=F(2), kiss=306),
    19: dict(cert='d19_theta_L19_7_c1083_2500_S19_orbit_cert.json', fam=('19', '7', '1083/2500'),
             R2=F(1842624983, 1071875000), det=F(23077, 122500), l1=F(3583, 2500), kiss=38),
}


def run(cmd, log):
    t0 = time.time()
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    with open(log, 'w') as fh:
        fh.write(p.stdout + '\nexit %d  wall %.1fs\n' % (p.returncode, time.time() - t0))
    assert p.returncode == 0, '%s exited %d (see %s)' % (cmd[2], p.returncode, log)
    return p.stdout


def main():
    workers = sys.argv[1] if len(sys.argv) > 1 else '4'
    dims = [int(a) for a in sys.argv[2:]] or sorted(STATED)
    os.makedirs(os.path.join(ROOT, 'logs'), exist_ok=True)
    for n in dims:
        s = STATED[n]
        cert = os.path.join(ROOT, 'certs', s['cert'])
        out = run([sys.executable, '-I', os.path.join(HERE, 'gate_verify_par.py'), cert, workers, 'icj', *s['fam']],
                  os.path.join(ROOT, 'logs', 'gate_d%d.log' % n))
        m = re.search(r'lattice identity \(icj .*?\): (\w+)\s+det G = (\S+)', out)
        assert m and m.group(1) == 'True' and F(m.group(2)) == s['det'], 'gate: Gram/det mismatch'
        assert F(re.search(r'R2max = (\S+)', out).group(1)) == s['R2'], 'gate: R2 mismatch'
        m = re.search(r'lambda1\^2 = (\S+) kissing = (\d+)', out)
        assert F(m.group(1)) == s['l1'] and int(m.group(2)) == s['kiss'], 'gate: lambda1/kissing mismatch'
        assert 'VERDICT PASS' in out
        out = run([sys.executable, '-I', os.path.join(HERE, 'verify_delaunay_2_par.py'), '--workers', workers, cert],
                  os.path.join(ROOT, 'logs', 'vd2_d%d.log' % n))
        for key, val in (('det_G_exact', s['det']), ('R_cov2_exact', s['R2']), ('lambda1_2_exact', s['l1'])):
            assert F(re.search(r'"%s": "([^"]+)"' % key, out).group(1)) == val, 'vd2: %s mismatch' % key
        assert int(re.search(r'"kissing": (\d+)', out).group(1)) == s['kiss'], 'vd2: kissing mismatch'
        assert '"status": "PASS"' in out
        print('n=%d: both verifiers exit 0; mu^2=%s det G=%s lambda1^2=%s kissing=%d as stated'
              % (n, s['R2'], s['det'], s['l1'], s['kiss']), flush=True)
    print('ALL STATED VALUES CONFIRMED for n =', dims)


if __name__ == '__main__':
    main()
