# PACKAGING NOTE: copy of the second-round auditor's summarize.py; the hard-coded absolute path of the
# search's s3_exact_triple_counts.txt was replaced by argv[1] (default: ../../../../data/f5_6/ relative
# to this file). Run it from the directory that holds logs/rowNN.log. Nothing else changed.
# Parse row logs, compare per-row triple counts with the search's published per-row counts
# (s3_exact_triple_counts.txt, read-only), and report coverage.
import re, glob, os, sys
search = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'data', 'f5_6', 's3_exact_triple_counts.txt')):
    if line.startswith('#') or not line.strip(): continue
    p = line.split(); search[int(p[0])] = (p[1], int(p[3]), int(p[5]))
rows = {}
for fn in sorted(glob.glob('logs/row[0-9][0-9].log')):
    u = int(fn[-6:-4]); t = open(fn).read()
    m1 = re.search(r'MI cosets per class:.*total=(\d+)', t)
    m2 = re.search(r'triples\(no inversion reduction\)=(\d+)\s+triples\(search-style reduction\)=(\d+)', t)
    m3 = re.search(r'SOLVED (\d+) triples .*solutions=(\d+), dead=(\d+), avg_nodes=([\d.]+), leaves=(\d+), solve_time=([\d.]+)s, total=([\d.]+)s', t)
    rows[u] = (m1 and int(m1.group(1)), m2 and int(m2.group(2)), m2 and int(m2.group(1)), m3 and m3.groups())
tot_sw = sum(v[2] for v in search.values()); done = 0; out = []
out.append('| u | class | MI cosets (mine / search) | triples (mine / search) | match | solved | solutions | leaves | dead | avg nodes | solve s |')
out.append('|---|---|---|---|---|---|---|---|---|---|---|')
for u in range(31):
    cid, mi, s3 = search[u]; r = rows.get(u)
    if not r or r[0] is None: out.append(f'| {u} | {cid} | – / {mi} | – / {s3} | not run | | | | | | |'); continue
    mine_mi, mine_t, noinv, sv = r
    ok = (mine_mi == mi) and (mine_t == s3)
    if sv and int(sv[0]) == mine_t: done += mine_t
    out.append(f'| {u} | {cid} | {mine_mi} / {mi} | {mine_t} / {s3} | {"yes" if ok else "NO"} | ' + (f'{sv[0]} | {sv[1]} | {sv[4]} | {sv[2]} | {sv[3]} | {sv[5]} |' if sv else 'running/not finished | | | | | |'))
out.append(f'\nTriples solved to completion: {done} of {tot_sw} ({100*done/tot_sw:.2f}%)')
print('\n'.join(out))
