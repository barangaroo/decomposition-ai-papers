"""Full SAT run of Lemmas 3 and 5 in shards: python3 run_shard.py SHARD NSHARDS processes the cases k with k % NSHARDS == SHARD
of each family, one at a time (CaDiCaL with LRAT output, then cake_lpr), and appends one record per case to
logs/<family>.shard<SHARD>.jsonl. merge_logs.py joins the shard files into logs/<family>.jsonl."""
import sys, os, json, time
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, HERE)
import drive, stab2, l43
shard, nsh = int(sys.argv[1]), int(sys.argv[2])
B = stab2.branches()
fams = [('l43', len(l43.BR), l43.build),
        ('stab79_76', len(B), lambda k: stab2.build(79, 76, B[k])),
        ('stab80_79', len(B), lambda k: stab2.build(80, 79, B[k])),
        ('stab78_71', len(B), lambda k: stab2.build(78, 71, B[k]))]
for name, n, builder in fams:
    log = os.path.join('logs', '%s.shard%d.jsonl' % (name, shard))
    done = set()
    if os.path.exists(log):
        done = {json.loads(l)['k'] for l in open(log) if json.loads(l)['ok']}
    t0 = time.time(); bad = 0
    with open(log, 'a') as L:
        for k in range(shard, n, nsh):
            if k in done: continue
            if name == 'l43' and l43.outside_groups(k) > 13:
                r = dict(claim=name, k=k, ok=True, method='count', outside=l43.outside_groups(k))
            elif name == 'l43':
                r = l43.certify_zsplit(k, drive.solve)      # refined by a third full window
            else:
                r = drive.solve((name, k, builder)); r['method'] = 'sat'
            L.write(json.dumps(r) + '\n'); L.flush()
            bad += not r['ok']
    assert bad == 0, (name, shard, bad)
    print('%s shard %d/%d done (%.0fs)' % (name, shard, nsh, time.time() - t0), flush=True)
