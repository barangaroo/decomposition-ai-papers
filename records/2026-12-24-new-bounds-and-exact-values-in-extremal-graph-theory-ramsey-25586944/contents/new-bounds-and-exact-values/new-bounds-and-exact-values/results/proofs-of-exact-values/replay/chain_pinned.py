#!/usr/bin/env python3
"""Run research/campaign/g8-chain/chain.py, the master check of the girth-8 table, on the ledgers exactly as they stood when the
check was run on 23 December 2026, without git.  chain.py itself fetches each ledger from a git branch; here each ledger is read from
pinned/<branch>@<commit>/research/..., an unchanged export of that commit (made with `git archive`).

usage (from results/proofs-of-exact-values):
    python3 replay/chain_pinned.py [chain.py options]        e.g.  --out OUTDIR            (fast: about 5 minutes)
                                                                   --hashes all --jobs 8 --out OUTDIR   (regenerates all CNFs)
Needs python-sat.  Expected: "158 of 182 table cells proved (67 of 71 marked new)" and "DEFECTS: 0".
One change of behaviour, for macOS only: worker pools that chain.py's adapters start from `python -c` scripts are made to fork, as
they do by default on Linux; with the macOS default (spawn) such a pool cannot start.  The pinned files are not modified."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
PINNED = [  # branch, commit, ledger folders: as printed by the run of 23 Dec 2026 (logs/chain_hashes_all.log of the original run: sources)
    ("claude/exact-g8-a", "5d31b69580", ["g8-a"]), ("claude/exact-g8-b", "74c335ba83", ["g8-b"]), ("claude/exact-g8-c", "e94fe3ca9f", ["g8-c"]),
    ("claude/exact-g8-d", "0012d68fc9", ["g8-d"]), ("claude/exact-g8-e", "9621934734", ["g8-e"]), ("claude/exact-g8-theory", "44a1bca2d6", ["g8-theory"]),
    ("claude/exact-g10-c", "47efe8ccf4", ["g8-m26-29", "g8-row24", "g8-m26-29-lp"]), ("claude/stoic-pasteur-l7fg7w", "399209f534", ["g8-m14"]),
    ("claude/exact-zar", "46997de991", ["g8-hard"]), ("claude/exact-g8-c", "e94fe3ca9f", ["g8-hard2"])]
def folder(b, h): return os.path.join(ROOT, "pinned", "%s@%s" % (b.split("/", 1)[1], h))
if __name__ == "__main__":
    H = os.path.join(ROOT, "research", "campaign", "g8-chain"); args = sys.argv[1:]
    for i, x in enumerate(args[:-1]):                     # chain.py changes into its own folder: make --out absolute first
        if x in ("--out", "--work", "--cache"): args[i + 1] = os.path.abspath(args[i + 1])
        if x == "--out": os.makedirs(args[i + 1], exist_ok=True)
    sys.argv = [H + "/chain.py"] + args
    sys.path.insert(0, H); os.chdir(H)
    import chain
    assert {b for b, _ in chain.SRC} | {"claude/exact-g8-c"} == {b for b, _, _ in PINNED}, "chain.py lists other branches than this table"
    def checkout(work, fetch):
        where = {}
        for b, h, ds in PINNED:
            for x in ds:
                d = folder(b, h); ok = os.path.isdir(os.path.join(d, chain.C_ + x))
                print("  %-34s %s  %s%s" % (b, h, x, "" if ok else "   (ledger absent)"))
                if ok: where[x] = d
        return where
    def fork_pools(sub):
        def run(code, *a, **k):
            return sub(code.replace("ProcessPoolExecutor(3)", "ProcessPoolExecutor(3, mp_context=__import__('multiprocessing').get_context('fork'))"), *a, **k)
        return run
    if sys.platform == "darwin": chain.A.sub = fork_pools(chain.A.sub)
    chain.checkout = checkout
    chain.main()
