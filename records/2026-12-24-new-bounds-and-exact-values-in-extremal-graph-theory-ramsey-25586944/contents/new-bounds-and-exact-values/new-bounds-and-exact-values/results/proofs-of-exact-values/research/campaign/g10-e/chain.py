#!/usr/bin/env python3
"""chain.py TL m,n:start:stop ...  For each cell try ub = start, start-1, ..., stop with cert.py,
stopping at the first failure.  Scheduling only."""
import subprocess, sys, ledger, os
H = os.path.dirname(os.path.abspath(__file__))
for c in sys.argv[2:]:
    mn, a, b = c.split(":"); m, n = map(int, mn.split(","))
    for ub in range(int(a), int(b) - 1, -1):
        v = ledger.verified().get((min(m, n), max(m, n)))
        if v and v[0] <= ub: continue
        r = subprocess.run([sys.executable, H + "/cert.py", str(m), str(n), str(ub), "--tl=" + sys.argv[1]], capture_output=True, text=True)
        print(r.stdout.strip(), r.stderr.strip()[-300:], flush=True)
        if "s VERIFIED UNSAT" not in r.stdout: break
