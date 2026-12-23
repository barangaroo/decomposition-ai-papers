import sys, os, json, hashlib, gzip, subprocess
ROOT = '/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite'
sys.path.insert(0, ROOT + '/src'); import audit
R = audit.records(); W = '/tmp/claude-0/s/621433997555/scratchpad/referee/tmp/'
CAKE = ['flock', ROOT + '/logs/.cake.lock', ROOT + '/tools/cake_lpr/cake_lpr']
LC = ROOT + '/tools/drat-trim/lrat-check'
for nm in sys.argv[1:]:
    prf, psha, csha = [r for r in R[nm] if os.path.exists(r[0])][0]
    cnf = [c for c in audit.gen_leaf(nm, csha) if hashlib.sha256(c).hexdigest()[:16] == csha][0]
    cf, pf = W + nm + '.cnf', W + nm + '.lrat'
    open(cf, 'wb').write(cnf); open(pf, 'wb').write(gzip.open(prf).read())
    def cake(c, p): return subprocess.run(CAKE + [c, p], capture_output=True, text=True).stdout.strip().replace('\n', ' ')[:80]
    print(nm, 'genuine cake:', cake(cf, pf))
    print(nm, 'genuine lrat-check:', subprocess.run([LC, cf, pf], capture_output=True, text=True).stdout.strip().splitlines()[-1:])
    # tamper 1: drop the last clause (a cube unit), fix header
    lines = cnf.decode().splitlines(); hdr = [i for i, l in enumerate(lines) if l.startswith('p cnf')][0]
    p = lines[hdr].split(); lines2 = lines[:-1]; lines2[hdr] = 'p cnf %s %d' % (p[2], int(p[3]) - 1)
    open(cf + '.t1', 'w').write('\n'.join(lines2) + '\n')
    print(nm, 'drop-last-unit cake:', cake(cf + '.t1', pf))
    # tamper 2: flip sign of the last unit
    lines3 = list(lines); u = int(lines3[-1].split()[0]); lines3[-1] = '%d 0' % (-u)
    open(cf + '.t2', 'w').write('\n'.join(lines3) + '\n')
    print(nm, 'flip-last-unit cake:', cake(cf + '.t2', pf))
    # tamper 3: drop a random proof addition line in the middle
    pl = open(pf).read().splitlines(); k = len(pl) // 2
    while ' d ' in pl[k]: k += 1
    open(pf + '.t3', 'w').write('\n'.join(pl[:k] + pl[k + 1:]) + '\n')
    print(nm, 'drop-proof-line cake:', cake(cf, pf + '.t3'))
    for f in (cf, pf, cf + '.t1', cf + '.t2', pf + '.t3'): os.remove(f)
