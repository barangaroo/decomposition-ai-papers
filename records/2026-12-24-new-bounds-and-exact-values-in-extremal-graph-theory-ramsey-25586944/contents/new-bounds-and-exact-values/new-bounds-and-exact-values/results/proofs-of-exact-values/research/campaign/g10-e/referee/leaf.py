"""regenerate leaf 0 of (22,24)<=62 (profile 2^11 3^12 5^1), check sha, run cadical then cake_lpr SEQUENTIALLY (proof on disk, own pipeline)."""
import subprocess, os, regen, enc2, hashlib
D = regen.deps[22, 24, 62]; p = os.environ["REFTMP"] + "/leaf.cnf"
M = enc2.build(22, 24, 63, lambda a, b: D[a, b][0], profile={2: 11, 3: 12, 5: 1}); enc2.write(M.enc, p); del M
print("cnf sha", hashlib.sha256(open(p, "rb").read()).hexdigest(), flush=True)
