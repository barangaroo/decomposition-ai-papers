import subprocess, os, sys, time, itertools
W = os.environ['WORK']; ms = [int(x) for x in sys.argv[1].split(',')]; lim = float(sys.argv[2])
for M in ms:
    pr = [(d, f, h) for d in range(3, 9) for f in range(d) for h in range(d - f)]; w = lambda p: 2*(p[0]-1) + p[1] - p[2]
    T = [t for t in itertools.combinations_with_replacement(sorted(pr, reverse=True), 4) if sum(p[2] for p in t) <= int(os.environ.get('ZM', 3)) and 4 + sum(map(w, t)) <= M]
    for t in sorted(T, key=lambda t: -sum(map(w, t))):
        a = '%d_%s' % (M, '_'.join(str(x) for p in t for x in p)); s = time.time(); f = open(W + '/ex_%s.txt' % a, 'w')
        r = subprocess.run('ulimit -v 2500000; ZM=%s NO8=1 exec timeout %g %s/exh42 %s' % (os.environ.get('ZM', 3), lim, W, a.replace('_', ' ')), shell=True, stdout=f, stderr=subprocess.DEVNULL).returncode; f.close()
        x = open(W + '/ex_%s.txt' % a).read().split('\n'); print(a, 'outer', M - 4 - sum(map(w, t)), 'DONE' if 'END' in x else 'unfinished rc=%d' % r, len(x) - 2, '%.0fs' % (time.time() - s), flush=True)
