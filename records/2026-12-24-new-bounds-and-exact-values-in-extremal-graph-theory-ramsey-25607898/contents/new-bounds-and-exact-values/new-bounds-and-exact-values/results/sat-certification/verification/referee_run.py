#!/usr/bin/env python3
"""Referee runner.
  referee_run.py validate      -- encoder sanity: brute force vs SAT, lex/nolex/degree agreement
  referee_run.py prove WORKDIR -- LRAT re-derivations + cake_lpr, SAT-at-value sanity
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import sys, os, csv, subprocess, time, hashlib, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import referee_encode as RE
from referee_checks import has_c4, has_c6, doubly_ok
from multiprocessing import Pool

BIN = '/tmp/claude-0/s/929936469962/scratchpad/satbin'
CAD, CAKE = f'{BIN}/cadical', f'{BIN}/cake_lpr'
CSV = os.path.join(HERE, '..', 'certified_cells.csv')


def solve(cnf, proof=None, tl=3600):
    args = ['timeout', str(tl), CAD, '-q']
    if proof: args += ['--lrat=true', cnf, proof]
    else: args += [cnf]
    o = subprocess.run(args, capture_output=True, text=True).stdout
    st = 'TIMEOUT'; model = set()
    for line in o.splitlines():
        if line.startswith('s '): st = line.split()[1]
        if line.startswith('v '): model |= {int(x) for x in line.split()[1:] if int(x) > 0}
    return st, model


def run_cell(m, n, E, fam, rd, cd, lex, path, proof=None):
    f, X = RE.build(m, n, E, fam, rd, cd, lex)
    RE.write(f, path)
    st, model = solve(path, proof)
    M = [[1 if X[i][j] in model else 0 for j in range(n)] for i in range(m)] if st == 'SATISFIABLE' else None
    return st, M


def check_model(M, E, fam, rd, cd, lex):
    ok = sum(map(sum, M)) >= E and not has_c4(M)
    if fam == '46': ok &= not has_c6(M)
    if lex: ok &= doubly_ok(M)
    ok &= all(sum(r) >= rd for r in M) and all(sum(c) >= cd for c in zip(*M))
    return ok


def brute_ex(m, n, fam):
    best = 0
    for bits in range(1 << (m * n)):
        k = bin(bits).count('1')
        if k <= best: continue
        M = [[(bits >> (i * n + j)) & 1 for j in range(n)] for i in range(m)]
        if has_c4(M) or (fam == '46' and has_c6(M)): continue
        best = k
    return best


def sat_max(m, n, fam, lex, tmp, dep=None):
    """largest E that is SAT (with optional degree pruning from dep=(V(m-1,n),V(m,n-1)))."""
    E = 0
    while True:
        rd = cd = 0
        if dep:
            rd = max(E + 1 - dep[0], 0) if dep[0] is not None else 0
            cd = max(E + 1 - dep[1], 0) if dep[1] is not None else 0
        st, M = run_cell(m, n, E + 1, fam, rd, cd, lex, tmp)
        if st == 'SATISFIABLE':
            assert check_model(M, E + 1, fam, rd, cd, lex), (m, n, fam, E + 1)
            E += 1
        else:
            assert st == 'UNSATISFIABLE'
            return E


def validate(tmpdir):
    os.makedirs(tmpdir, exist_ok=True)
    tmp = os.path.join(tmpdir, 'v.cnf')
    print('== encoder validation ==', flush=True)
    # brute force (no SAT) vs my encoder, with and without lex
    bad = 0
    for fam in ('4', '46'):
        for m in range(1, 5):
            for n in range(m, 5):
                if m * n > 16: continue
                b = brute_ex(m, n, fam)
                s1 = sat_max(m, n, fam, False, tmp); s2 = sat_max(m, n, fam, True, tmp)
                if not (b == s1 == s2): bad += 1
                print(f'  fam {fam} {m}x{n}: brute={b} sat_nolex={s1} sat_lex={s2} {"ok" if b==s1==s2 else "MISMATCH"}', flush=True)
    # lex vs nolex vs lex+degree pruning on larger cells, compared with the CSV
    V = {(r['fam'], int(r['m']), int(r['n'])): int(r['value']) for r in csv.DictReader(open(CSV))}
    def g(f, a, b): return V.get((f, min(a, b), max(a, b)))
    for fam, cells in (('4', [(3, 5), (4, 5), (4, 6), (5, 5), (5, 6), (5, 7), (6, 6), (6, 7)]),
                       ('46', [(3, 5), (4, 5), (4, 6), (5, 5), (5, 6), (5, 7), (6, 6)])):
        for m, n in cells:
            s1 = sat_max(m, n, fam, False, tmp)
            s2 = sat_max(m, n, fam, True, tmp)
            s3 = sat_max(m, n, fam, True, tmp, dep=(g(fam, m - 1, n), g(fam, m, n - 1)))
            c = V.get((fam, m, n))
            okk = s1 == s2 == s3 == c
            bad += not okk
            print(f'  fam {fam} {m}x{n}: nolex={s1} lex={s2} lex+deg={s3} csv={c} {"ok" if okk else "MISMATCH"}', flush=True)
    os.remove(tmp)
    print(f'VALIDATION mismatches={bad}', flush=True)


def sha(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): h.update(b)
    return h.hexdigest()


def prove_job(a):
    fam, m, n, value, E, rd, cd, tag, wd = a
    cnf = os.path.join(wd, f'{fam}_{m}_{n}_{E}.cnf'); prf = cnf[:-4] + '.lrat'
    f, X = RE.build(m, n, E, fam, rd, cd, True); RE.write(f, cnf)
    t0 = time.time(); st, _ = solve(cnf, prf); ts = time.time() - t0
    chk = ''; tc = 0; psz = os.path.getsize(prf) if os.path.exists(prf) else 0
    if st == 'UNSATISFIABLE':
        t1 = time.time()
        chk = subprocess.run([CAKE, cnf, prf], capture_output=True, text=True).stdout.strip().splitlines()
        chk = chk[-1] if chk else ''; tc = time.time() - t1
    psha = sha(prf) if os.path.exists(prf) else ''
    csha = sha(cnf)
    for p in (prf, cnf):
        if os.path.exists(p): os.remove(p)
    # SAT sanity at value: same structure, degree bounds recomputed for E=value
    rdv = max(rd - 1, 0) if rd else 0; cdv = max(cd - 1, 0) if cd else 0
    scnf = os.path.join(wd, f's_{fam}_{m}_{n}_{value}.cnf')
    sst, M = run_cell(m, n, value, fam, rdv, cdv, True, scnf)
    os.remove(scnf)
    sok = sst == 'SATISFIABLE' and check_model(M, value, fam, rdv, cdv, True)
    return (tag, fam, m, n, value, E, rd, cd, st, round(ts, 1), chk, round(tc, 1), psz, csha, psha, sst, sok)


def prove(wd):
    os.makedirs(wd, exist_ok=True)
    rows = list(csv.DictReader(open(CSV)))
    new = [r for r in rows if r['table_status'].startswith('NEW')]
    pick = {('4', 8, 9), ('4', 10, 10), ('4', 11, 13), ('4', 12, 12), ('4', 13, 14), ('4', 13, 16),
            ('4', 14, 15), ('4', 15, 15), ('4', 14, 17), ('4', 15, 16),
            ('46', 7, 10), ('46', 9, 9), ('46', 10, 10), ('46', 8, 16), ('46', 12, 13), ('46', 13, 14),
            ('46', 14, 14), ('46', 14, 15), ('46', 15, 15)}
    small = [r for r in rows if r['table_status'].startswith('small')]
    # spread of small cells: every 25th
    small_pick = small[::25]
    other = [r for r in rows if (r['fam'], int(r['m']), int(r['n'])) in pick] + small_pick
    jobs = []
    for tag, lst in (('NEW', new), ('OTHER', other)):
        for r in lst:
            jobs.append((r['fam'], int(r['m']), int(r['n']), int(r['value']), int(r['unsat_at']),
                         int(r['rowdeg']), int(r['coldeg']), tag, wd))
    jobs.sort(key=lambda j: j[1] * j[2])
    print('tag\tfam\tm\tn\tvalue\tunsat_at\trowdeg\tcoldeg\tstatus\tsolve_s\tcake_lpr\tcheck_s\tproof_bytes\tcnf_sha\tproof_sha\tSAT@value\tmodel_ok', flush=True)
    npass = 0; nfail = 0
    with Pool(4) as P:
        for res in P.imap_unordered(prove_job, jobs):
            print('\t'.join(map(str, res)), flush=True)
            good = res[8] == 'UNSATISFIABLE' and res[10] == 's VERIFIED UNSAT' and res[16]
            npass += good; nfail += not good
    print(f'PROVE passed={npass} failed={nfail} (NEW={len(new)}, OTHER={len(other)})', flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'validate': validate(sys.argv[2] if len(sys.argv) > 2 else '/tmp/claude-0/s/929936469962/scratchpad/refw')
    else: prove(sys.argv[2])
