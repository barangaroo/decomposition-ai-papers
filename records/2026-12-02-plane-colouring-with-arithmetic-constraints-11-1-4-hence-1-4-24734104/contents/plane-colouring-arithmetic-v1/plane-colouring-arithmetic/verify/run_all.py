#!/usr/bin/env python3
"""Run every check in this package (standard library only; python-sat is optional).

    python3 verify/run_all.py            # all checks, two at a time
    python3 verify/run_all.py --quick    # skip the two exact X-114 tiling verifiers (about 15 min)
    python3 verify/run_all.py --jobs 1   # one at a time

Each check runs in its own process; its output goes to logs/package_run/<name>.log.
The script exits non-zero if any check fails.
"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PY = sys.executable
SNAP = [f'x114/snapped/snapped_{n:02d}.json' for n in range(6)]
CAND = sorted('x114/candidates/' + f for f in os.listdir(os.path.join(ROOT, 'x114/candidates')))


def checks(quick):
    c = [
        # (name, cwd relative to ROOT, argv, text that must appear in the output)
        ('lab_verify68', 'rational-horizontal', [PY, '-I', 'verify.py'], 'Every three-colouring excluded'),
        ('lab_verify42', 'rational-horizontal', [PY, '-I', 'verify42.py', 'distance-42-points.json', 'distance-42-colours.json'], 'proper four-colouring checked'),
        ('cr_lattice_witnesses', '.', [PY, 'verify/cr_lattice_witnesses.py'], 'ALL LATTICE-WITNESS CHECKS PASS'),
        ('cr_denominator_test', '.', [PY, '-I', 'verify/cr_denominator_test.py'], 'DENOMINATOR-TEST FINITE CHECKS PASS'),
        ('cr_single_radical_and_h25', '.', [PY, 'verify/cr_single_radical_and_h25.py'], 'SINGLE-RADICAL AND H_25 CHECKS PASS'),
    ]
    if not quick:
        for n in range(6):
            c.append((f'cr_x6_tilings_{n:02d}', '.', [PY, '-I', 'verify/cr_x6_tilings.py', SNAP[n]], '"PASS": true'))
        for n, f in enumerate(CAND):
            c.append((f'lab_verify_x6_exact_{n:02d}', 'x114', [PY, '-I', 'verify_x6_exact.py', f[len('x114/'):]], 'VERDICT: PASS'))
    return c


def run(item):
    name, cwd, argv, must = item
    t = time.time()
    r = subprocess.run(argv, cwd=os.path.join(ROOT, cwd), capture_output=True, text=True)
    dt = time.time() - t
    out = r.stdout + r.stderr
    with open(os.path.join(ROOT, 'logs/package_run', name + '.log'), 'w') as f:
        f.write('$ ' + ' '.join(a if a != PY else 'python3' for a in argv) + f'   (cwd {cwd})\n')
        f.write(out)
        f.write(f'\n[exit {r.returncode}, {dt:.1f} s]\n')
    ok = r.returncode == 0 and must in out
    return name, ok, dt


def main():
    quick = '--quick' in sys.argv
    jobs = 2
    if '--jobs' in sys.argv:
        jobs = int(sys.argv[sys.argv.index('--jobs') + 1])
    os.makedirs(os.path.join(ROOT, 'logs/package_run'), exist_ok=True)
    t0 = time.time()
    bad = 0
    with ThreadPoolExecutor(jobs) as ex:
        for name, ok, dt in ex.map(run, checks(quick)):
            print(f'{"PASS" if ok else "FAIL"}  {name:32s} {dt:7.1f} s', flush=True)
            bad += not ok
    print(f'{"ALL CHECKS PASSED" if not bad else f"{bad} CHECK(S) FAILED"} in {time.time() - t0:.0f} s'
          + (' (quick mode: X-114 tilings skipped)' if quick else ''))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
