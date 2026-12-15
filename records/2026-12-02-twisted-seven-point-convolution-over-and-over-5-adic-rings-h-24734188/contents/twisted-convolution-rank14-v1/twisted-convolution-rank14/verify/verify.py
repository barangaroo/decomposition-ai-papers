#!/usr/bin/env python3
"""Run every check in this package.  Python 3.8+, standard library only.

    python3 verify/verify.py                      # all checks except the ternary certificates
    python3 verify/verify.py --p011 PATH          # also the ternary checks; PATH is the zip
                                                  # zuiddam-w-state-ranks-certificates.zip from
                                                  # doi:10.5281/zenodo.24530819 (or a folder
                                                  # holding its two certificate JSON files)

Exit code 0 iff every check that was run passed.
"""
import hashlib, os, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ALG = os.path.join(ROOT, 'certificates', 'algebra')
TEN = os.path.join(ROOT, 'certificates', 'tensor')

SHA256 = {
    'certificates/algebra/f5_twisted_rank14.json': 'd7a5e5c0d299282dbfe923d0ebce4cf264828f75f686c437928365118deff3e3',
    'certificates/algebra/build_f5.py': 'e804fa4927993690b50b06b29d95aa90a78b9699db2d22d5833d96f3274d788d',
    'certificates/algebra/replay_f5.py': '8b69e0f9a0c534f8ea53609011f1de41470851432b1cba748dfccca8cfe75ea1',
    'certificates/algebra/replay_packed.py': '74a2c0cdebd36a66b6d02553b103c34704d21f887372fbdaa1a3da9e34f8faf1',
    'certificates/algebra/replay_precision.py': '2b72406b0bf39f549646744bdec17e0b9c7bdd2101af10eec42c86f43450606e',
    'certificates/tensor/gold7.json': '1c938427ea64084cc2192ef3ff5f09cb24f45c93cf86f673622b0d42f6c8a389',
    'certificates/tensor/certificate.py': '2d14e2b994068a19c134b82f7346bf606b98e39f1a333ad923799c7c96ef0bcd',
    'certificates/tensor/orbits.py': '7615cae9ce21fa0a9bb7cc937ce332a17a5c451a8811f555d9be8f7d2e0539d9',
    'certificates/tensor/truth_orbits.py': 'ab64e7085fc1cfce22ee67e8e64e20833146d76f7c70e9040af473b22f7e69bc',
}

failures = []


def sha(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def run(label, args, cwd, expect=None):
    t = time.time()
    r = subprocess.run([sys.executable] + args, cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, universal_newlines=True)
    out = r.stdout.rstrip()
    ok = r.returncode == 0 and (expect is None or expect in out)
    print(f'== {label}  ({time.time() - t:.1f} s)')
    if out:
        print(out)
    print(f'-> {"PASS" if ok else "FAIL"}\n')
    if not ok:
        failures.append(label)


def main():
    p011 = None
    if '--p011' in sys.argv:
        p011 = os.path.abspath(sys.argv[sys.argv.index('--p011') + 1])
    print(f'Python {sys.version.split()[0]}\n')

    print('== 0. sha256 of shipped certificates and original scripts')
    for rel, h in SHA256.items():
        got = sha(os.path.join(ROOT, rel))
        ok = got == h
        print(f'{"ok " if ok else "BAD"} {got[:16]}...  {rel}')
        if not ok:
            failures.append('sha256 ' + rel)
    print()

    # Statement 1 and 2: twisted 7-point convolution over F5 and Z/5^h
    run('1. gate_f5_convolution.py (clean-room: JSON over F5; own Hensel-lifted construction mod 5^h)',
        [os.path.join(HERE, 'gate_f5_convolution.py')], ROOT,
        'ALL F5/5-ADIC CONVOLUTION GATE CHECKS PASSED')
    run('2. original replay_f5.py', ['replay_f5.py'], ALG)
    run('3. original replay_packed.py', ['replay_packed.py'], ALG)
    run('4. original replay_precision.py', ['replay_precision.py'], ALG)
    with tempfile.TemporaryDirectory() as tmp:
        shutil.copy(os.path.join(ALG, 'build_f5.py'), tmp)
        run('5. original build_f5.py in a temporary copy (regenerates the JSON)', ['build_f5.py'], tmp)
        gen = os.path.join(tmp, 'f5_twisted_rank14.json')
        ok = os.path.exists(gen) and sha(gen) == SHA256['certificates/algebra/f5_twisted_rank14.json']
        print(f'== 5b. regenerated JSON byte-identical to shipped JSON: {"PASS" if ok else "FAIL"}\n')
        if not ok:
            failures.append('build_f5 byte identity')

    # Statement 3: Frobenius-closed gate bank at seven bits
    run('6. gate_gold7.py (clean-room)', [os.path.join(HERE, 'gate_gold7.py')], ROOT,
        'ALL GOLD7 GATE CHECKS PASSED')
    run('7. original certificate.py', ['certificate.py'], TEN)
    run('8. original truth_orbits.py', ['truth_orbits.py'], TEN)
    run('9. original orbits.py', ['orbits.py'], TEN)
    run('10. gate_two_orbit_bound.py (arithmetic for a remark; not a claimed result)',
        [os.path.join(HERE, 'gate_two_orbit_bound.py')], ROOT)

    # Statement 4: ternary group algebras
    if p011:
        run('11. gate_ternary.py (clean-room; P-011 certificates)',
            [os.path.join(HERE, 'gate_ternary.py'), p011], ROOT, 'ALL TERNARY GATE CHECKS PASSED')
    else:
        print('== 11. gate_ternary.py SKIPPED: pass --p011 <zuiddam-w-state-ranks-certificates.zip>\n')

    if failures:
        print('FAILED:', ', '.join(failures))
        sys.exit(1)
    print('ALL CHECKS RUN PASSED' + ('' if p011 else ' (ternary checks skipped)'))


if __name__ == '__main__':
    main()
