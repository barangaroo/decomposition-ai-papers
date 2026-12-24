"""earlytest.py SCRATCH: cert.prove(early=...) with stand-in binaries: solver stopped by the early rule in various ways."""
import os, sys
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import cert
d = sys.argv[1] + "/early"; os.makedirs(d, exist_ok=True); cert.BIN = d
def b(n, s): open(d + "/" + n, "w").write("#!/bin/bash\nP=\"${@: -1}\"\n" + s); os.chmod(d + "/" + n, 0o755)
L = 'exec 9>"$P"; echo "1 0" >&9; trap "%s" TERM; for i in $(seq 60); do sleep .1; done; exit 0'
for name, cad, cake in (("stopped, dies by signal", 'exec 9>"$P"; echo "1 0" >&9; for i in $(seq 60); do sleep .1; done', 'echo "s VERIFIED UNSAT"; cat "$P" >/dev/null'),
                        ("stopped, exits 0, checker says verified", L % "exit 0", 'echo "s VERIFIED UNSAT"; cat "$P" >/dev/null'),
                        ("stopped, exits 20, checker rejects", L % "exit 20", 'cat "$P" >/dev/null; echo "c not derived"'),
                        ("stopped, exits 20 with complete proof", L % "exit 20", 'cat "$P" >/dev/null; echo "s VERIFIED UNSAT"')):
    b("cadical", cad); b("cake_lpr", cake); open(d + "/x.cnf", "w").write("p cnf 0 0\n")
    print("%-42s" % name, cert.prove(d + "/x.cnf", 9, early=lambda t: t > 1)[0])
