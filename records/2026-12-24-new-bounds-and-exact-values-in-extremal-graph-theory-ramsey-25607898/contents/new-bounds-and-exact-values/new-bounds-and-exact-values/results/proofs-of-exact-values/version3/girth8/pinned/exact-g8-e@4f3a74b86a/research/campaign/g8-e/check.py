#!/usr/bin/env python3
"""Audit of thread g8-e.  usage: check.py [--hashes N|all] [--jobs J]
1. every root: cases/NAME.csv holds a verified row for EVERY pair of run_cert.cover, with the expected encoder arguments;
2. --hashes: regenerate CNFs (N random ones per root, or all) and compare sha256;
3. witness graphs of the cells: size, edge count, girth >= 8 (BFS);
4. derived cells by Lemma 2 arithmetic.  Writes certified.csv and deps.csv for the roots that are complete."""
import argparse, csv, hashlib, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import run_cert as R, validate2 as V
from validate import girth_ok
H = R.H; GD = 'origin/claude/exact-g8-d:research/campaign/g8-d/certified.csv'; CERT = H + '/../../results/bipartite-girth8-rect/certs/'
NEED = {'17_2n+16_from18': [(17, 18, 52)], '18_2n+18_from18': [(18, 18, 54), (18, 19, 56), (18, 20, 58)], '18_2n+17_from23': [(18, 23, 63)]}
ROOTS = [('S17_25_16', 17, 25, 16, '', []),
         ('S19_22_21', 19, 22, 21, '3:5', ['18_2n+18_from18']),
         ('S18_23_18', 18, 23, 18, '2:6', ['17_2n+16_from18']),
         ('S19_25_20', 19, 25, 20, '3:3+2:8', ['18_2n+18_from18', '18_2n+17_from23'])]
DERIVED = {'S17_25_16': [], 'S19_22_21': [(19, 23), (19, 24)], 'S18_23_18': [(18, 24), (18, 25), (18, 26), (18, 27)], 'S19_25_20': [(19, 26)]}
def external():
    """(m,n)->ex of the rows of thread g8-d whose verdict is a verified proof (its CNF hashes are re-checked separately, see README)"""
    t = subprocess.run(['git', '-C', H, 'show', GD], capture_output=True, text=True).stdout
    return {(int(r['m']), int(r['n'])): int(r['ex']) for r in csv.DictReader(t.splitlines()) if r['verdict'].startswith(('s VERIFIED UNSAT', 'WRITTEN PROOF'))}
def cnf_sha(args):
    f = tempfile.mktemp('.cnf'); a = args.split()
    subprocess.run([sys.executable, H + '/encode_pts.py'] + a[:5] + [f] + a[5:], check=True)
    s = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return s
def witness(m, n, e):
    L = V.load(f'{CERT}b46_m{m}_n{n}_e{e}.g6', m, n)
    assert len(L) == n and sum(map(len, L)) == e and girth_ok(m, L); return True
if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('--hashes', default='0'); ap.add_argument('--jobs', type=int, default=4); a = ap.parse_args()
    known = external(); out = []; deps = []; rnd = random.Random(0)
    for name, m, L, W, am, dp in ROOTS:
        rules = [tuple(map(int, r.split(':'))) for r in am.replace('+', ',').split(',') if r]
        want = {(D, '-'.join(map(str, p))): f"{m} {L} {W} {D} {'-'.join(map(str, p))} --gamma" + (f' --amin {am}' if am else '') for D, p in R.cover(m, L, W, rules)}
        p = f'{H}/cases/{name}.csv'; rows = list(csv.DictReader(open(p))) if os.path.exists(p) else []
        ok = {(int(r['D']), r['parts']): r for r in rows if r['verdict'] == 's VERIFIED UNSAT'}
        bad = [r for r in rows if r['verdict'] == 'SAT']; miss = [k for k in want if k not in ok or ok[k]['args'] != want[k]]
        print(f'{name}: {len(want) - len(miss)}/{len(want)} verified, SAT rows {len(bad)}, missing e.g. {miss[:4]}')
        ks = [k for k in want if k in ok]; ks = ks if a.hashes == 'all' else rnd.sample(ks, min(int(a.hashes), len(ks)))
        with ThreadPoolExecutor(a.jobs) as ex: h = list(ex.map(lambda k: cnf_sha(want[k]) == ok[k]['cnf_sha'], ks))
        print(f'   CNF hashes regenerated: {sum(h)}/{len(h)} match'); assert all(h)
        if miss or bad: continue
        lack = [c for d in dp for c in NEED[d] if known.get(c[:2], 999) > c[2]]
        if lack: print('   all cases verified, but NOT certified: unproved inputs', lack); continue
        e = 2 * L + W - 1; witness(m, L, e); S = [ok[k] for k in sorted(want)]
        j = lambda f: hashlib.sha256('\n'.join(r[f] for r in S).encode()).hexdigest()
        out.append(['girth8', m, L, e, j('cnf_sha'), j('proof_sha'), sum(int(r['proof_bytes']) for r in S), f's VERIFIED UNSAT ({len(S)} cases)', round(sum(float(r['seconds']) for r in S), 1), f'cases/{name}.csv; sha columns hash the newline-joined per-case hashes in sorted (D, parts-string) order'])
        for d in dp: deps.append([m, L, f'rule --amin {am}', d])
        known[m, L] = e; k = W - 1; prev = (m, L)
        for mm, n in DERIVED[name]:
            assert n > k + 1; witness(mm, n, 2 * n + k)
            out.append(['girth8', mm, n, 2 * n + k, '', '', '', 'WRITTEN PROOF: PROOF.md Lemma 2', '', f'from ex{prev}<={2 * prev[1] + k}']); deps.append([mm, n, 'Lemma 2', f'ex{prev}<={2 * prev[1] + k}']); prev = (mm, n)
    # aux rows that need only g8-d inputs: (m, n, ex, input cell, input ex)
    for m, n, e, c, u in [(17, 21, 58, (17, 20), 56), (17, 22, 60, (17, 21), 58), (17, 23, 62, (17, 22), 60), (17, 24, 64, (17, 23), 62),
                          (18, 21, 60, (18, 20), 58), (18, 22, 62, (18, 21), 60), (19, 21, 63, (19, 20), 60)]:
        if known.get(c, 999) > u: print('aux', (m, n), 'waits for', c); continue
        assert e + 1 - (e + 1) // n > u; witness(m, n, e); known[m, n] = e      # min-degree column deletion
        out.append(['girth8', m, n, e, '', '', '', 'WRITTEN PROOF: min-degree column deletion', '', f'from ex{c}<={u}']); deps.append([m, n, 'deletion', f'ex{c}<={u}'])
    w = lambda f, h, r: csv.writer(open(f'{H}/{f}', 'w'), lineterminator='\n').writerows([h] + r)
    w('certified.csv', 'family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args'.split(','), out)
    w('deps.csv', ['m', 'n', 'used_in', 'bound'], deps); print('certified.csv rows:', len(out))
