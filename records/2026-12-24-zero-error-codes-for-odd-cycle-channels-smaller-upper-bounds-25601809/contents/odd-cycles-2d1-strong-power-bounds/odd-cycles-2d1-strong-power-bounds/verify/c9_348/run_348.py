"""Replay of the computer-assisted parts of Theorem 4 (alpha(C_9^4) <= 348).
Default (a few minutes): the exhaustive enumerations (maximum sets of C_9^2, three-axis overlaps, window colourings,
outlier sets), a check that the archived logs of the full SAT runs list every case as certified, and a fresh solve and
LRAT check (CaDiCaL + cake_lpr) of a random sample of the cases, including a comparison of the CNF hashes with the logs.
--full: regenerate and check every LRAT proof (the logs record the method of each case: SAT cases and third-window SAT
subcases are re-solved and re-checked, counts are recomputed; a few core-hours; LAB_CORES or 4 worker processes).
The LRAT proofs themselves are not shipped; without --full, unsampled SAT verdicts are the logged results.
Requires cadical and cake_lpr on PATH. Prints its final line only after every assertion holds."""
import sys, os, json, random, subprocess, hashlib
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, HERE)
FULL = '--full' in sys.argv
SAMPLE = 12
def run(script, expect):
    out = subprocess.run([sys.executable, '-B', script], capture_output=True, text=True)
    assert out.returncode == 0, (script, out.stdout[-2000:], out.stderr[-2000:])
    for e in expect:
        assert e in out.stdout, (script, e, out.stdout)
    print('[ok]', script, '|', out.stdout.strip().splitlines()[-1])
run('c9sq.py', ['alpha(C9^2) = 18 number of maximum sets 36'])
run('threeaxis.py', ['triples with all three overlaps >= 10: 0'])
run('topo.py', ['survivors of round 1 36', "survivor classes {'TA': 18, 'TB': 9, 'TC': 9}", 'survivors of round 2 9 all in orbit of TC: True', 'T_C forced slices [37, 40, 38, 39, 39, 38, 40, 37, 41]'])
run('test_encodings.py', ['totalizer encodings agree with brute force on 2088 cases'])
run('outliers.py', ['min f = 2', 'all outlier sets (nonempty, all translates): 21951', 'Lemma 4 (a) holds', 'two slices of |V| + |V in the two slices| = 10'])
import stab2, l43, drive
FULL_TASKS = []
def _full_one(j):
    t = FULL_TASKS[j]
    return drive.solve(t)
B = stab2.branches()
claims = {'stab79_76': (len(B), lambda k: stab2.build(79, 76, B[k])),
          'stab80_79': (len(B), lambda k: stab2.build(80, 79, B[k])),
          'stab78_71': (len(B), lambda k: stab2.build(78, 71, B[k])),
          'l43': (len(l43.BR), l43.build)}
for name, (n, builder) in claims.items():
    rows = [json.loads(l) for l in open(os.path.join('logs', name + '.jsonl'))]
    ks = {r['k'] for r in rows if r['ok'] and r['claim'] == name}
    assert ks == set(range(n)), (name, n, len(ks))
    sha = {r['k']: r['cnf_sha'] for r in rows if r['ok'] and 'cnf_sha' in r}
    counted = [r['k'] for r in rows if r['ok'] and r.get('method') == 'count']
    zsplit = [r for r in rows if r['ok'] and r.get('method') == 'zsplit']
    assert len(sha) + len(counted) + len(zsplit) == n
    for k in counted:                       # counting step (Lemma 5 only): recomputed for every such case
        assert name == 'l43' and l43.outside_groups(k) > 13, (name, k)
    zsat = []
    for r in zsplit:                        # third-window refinement: the subcase list and every count are recomputed
        k = r['k']; subs = l43.zsubcases(k)
        assert [(s['pz'], s['G']) for s in r['subcases']] == [(pz, l43.S18.index(G)) for pz, G in subs], k
        for i, (s, (pz, G)) in enumerate(zip(r['subcases'], subs)):
            if s['method'] == 'count': assert l43.outside_groups_z(k, pz, G) > 13, (k, pz)
            else: zsat.append((k, i, pz, G, s['cnf_sha']))
    print('[ok] log %s: all %d cases certified (%d by cake_lpr VERIFIED UNSAT, %d by the counting step, %d by a third-window split with %d SAT subcases; counts and subcase lists recomputed now)' % (name, n, len(sha), len(counted), len(zsplit), len(zsat)))
    if FULL:                                # regenerate and check every proof, following the recorded case structure
        tasks = [(name, k, builder) for k in sorted(sha)]
        tasks += [('l43z_%d' % k, i, (lambda _i, k=k, pz=pz, G=G: l43.build_z(k, pz, G))) for (k, i, pz, G, h) in zsat]
        want = dict(((t[0], t[1]), sha[t[1]]) for t in tasks if t[0] == name)
        want.update({('l43z_%d' % k, i): h for (k, i, pz, G, h) in zsat})
        FULL_TASKS[:] = tasks
        from multiprocessing import get_context
        with get_context('fork').Pool(int(os.environ.get('LAB_CORES', '4'))) as pool:
            for j, res in enumerate(pool.imap_unordered(_full_one, range(len(tasks)), chunksize=1)):
                assert res['ok'] and res['cnf_sha'] == want[(res['claim'], res['k'])], res
        print('[ok] %s: all %d LRAT proofs regenerated and accepted, hashes match the log' % (name, len(tasks)))
        continue
    if zsat:
        random.seed(99)
        for (k, i, pz, G, h) in random.sample(zsat, min(SAMPLE, len(zsat))):
            r = drive.solve(('l43z_%d' % k, i, lambda _i, k=k, pz=pz, G=G: l43.build_z(k, pz, G)))
            assert r['ok'] and r['cnf_sha'] == h, (k, i, r)
        print('[ok] l43: %d sampled third-window subcases re-solved, hashes match, LRAT proofs accepted' % min(SAMPLE, len(zsat)))
    random.seed(2026 + n)
    for k in random.sample(sorted(sha), SAMPLE):
        r = drive.solve((name, k, builder))
        assert r['ok'] and r['cnf_sha'] == sha[k], (name, k, r)
    print('[ok] %s: %d sampled cases re-solved, CNF hashes match the log, LRAT proofs accepted' % (name, SAMPLE))
print('Theorem 4 replay: all enumerations and %s SAT cases verified.' % ('all' if FULL else 'sampled'))
