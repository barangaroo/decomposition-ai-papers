#!/usr/bin/env python3
"""Run research/campaign/g8-chain/chain.py, the master check of the girth-8 table, without git, on the ledgers exactly as they stood in
its run without cache of 24 December 2026 (logs/nocache_b239a0a4.txt of that program). chain.py itself fetches each ledger from a git
branch; here each is read from version3/girth8/pinned/<branch>@<commit>/research/..., an export of that
commit (`git archive`) with unchanged files; folders that the check does not read are left out.
usage (from results/proofs-of-exact-values):
    python3 replay/chain_pinned.py --out OUTDIR [--hashes all --jobs 8]
Needs python-sat. The run works on a temporary copy of pinned/ and of the program, because chain.py writes derived files next to them.
Expected: "182 of 182 table cells proved (71 of 71 marked new)" and "DEFECTS: 0".
On macOS, pools that the adapters start from `python -c` scripts are made to fork, as they do by default on Linux."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import json, os, shutil, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.join(os.path.dirname(HERE), "version3", "girth8")
if __name__ == "__main__":
    args = sys.argv[1:]
    for i, x in enumerate(args[:-1]):
        if x in ("--out", "--cache"): args[i + 1] = os.path.abspath(args[i + 1])
        if x == "--out": os.makedirs(args[i + 1], exist_ok=True)
    TABLE = json.load(open(os.path.join(ROOT, "pinned", "commits.json")))        # [branch, commit, ledger folders]
    W = tempfile.mkdtemp(); shutil.copytree(os.path.join(ROOT, "pinned"), os.path.join(W, "pinned"))
    shutil.copytree(os.path.join(ROOT, "research", "campaign", "g8-chain"), os.path.join(W, "research", "campaign", "g8-chain"))
    shutil.copytree(os.path.join(ROOT, "research", "campaign", "g8-d-hard"), os.path.join(W, "research", "campaign", "g8-d-hard"))
    for x in ("bipartite-girth8-rect", "sat-certification"): shutil.copytree(os.path.join(ROOT, "research", "results", x), os.path.join(W, "research", "results", x))
    H = os.path.join(W, "research", "campaign", "g8-chain"); sys.argv = [H + "/chain.py"] + args; sys.path.insert(0, H); os.chdir(H)
    import chain
    assert {(b.split("/", 1)[1], x) for b, l in chain.SRC for x in l} <= {(b, x) for b, _, l in TABLE for x in l}, "chain.py reads a ledger that is not pinned here"
    def checkout(work, fetch):
        where = {}
        for b, h, ds in TABLE:
            for x in ds:
                d = os.path.join(W, "pinned", "%s@%s" % (b, h)); assert os.path.isdir(os.path.join(d, chain.C_ + x)), (b, x)
                print("  %-34s %s  %s" % (b, h, x)); where[x] = d
        return where
    if sys.platform == "darwin":
        sub = chain.A.sub
        chain.A.sub = lambda code, *a, **k: sub(code.replace("ProcessPoolExecutor(3)", "ProcessPoolExecutor(3, mp_context=__import__('multiprocessing').get_context('fork'))"), *a, **k)
    chain.checkout = checkout
    try: chain.main()
    finally: os.chdir(HERE); shutil.rmtree(W, ignore_errors=True)
