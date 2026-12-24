# Fresh regeneration and re-check of every leaf (2026-12-23)

The original leaf CNFs and LRAT proofs (about 24 GB) were deleted after the first run. On 2026-12-23 every one of the 2874 leaves in `PROOF_HASHES.tsv` was rebuilt and checked again from scratch with `src/regen_check.py`. For each leaf the script regenerated the CNF from `src/` and asserted that its SHA-256 equals the pinned `cnf_sha256`. It then solved the CNF with CaDiCaL (`cadical -q --lrat --binary=false`), checked the new LRAT proof with cake_lpr, and deleted both files.

Tools: CaDiCaL 3.1.1, cake_lpr at commit 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2, nauty geng 2.9.3, Python 3.12 with python-sat 1.9.dev25 and networkx 3.7, on an 18-core Apple Silicon Mac with 128 GB RAM.

Totals: all 2874 regenerated CNFs matched their pinned SHA-256. All 2874 new proofs gave `s VERIFIED UNSAT` from cake_lpr, with no failures and no timeouts. The run took 2943 s of wall time on 8 parallel jobs and about 18 800 CPU-seconds of solving and checking. The largest single LRAT proof was 2.2 GB, and the peak memory of one process was 4.3 GB.

Coverage: `regen_tree_2026-12-23.out` is the output of the case-tree check in `src/audit.py` computed from these new verdicts only. It reports that 2804 of the 2804 case groups are covered and `ALL CASES COVERED (R(K_{2,5},K_{2,8}) = 22): True`. The unmodified `src/audit.py tree` gave identical output when run on the same verdicts.

Files: `regen_2026-12-23.txt` has one line per leaf, giving the CNF hash match, solve and check seconds, the status and the cake_lpr verdict.

To rerun, put cadical, cake_lpr and geng on PATH, or name them in CADICAL, CAKE_LPR and GENG:

    python3 src/regen_check.py run --work SCRATCH --results SCRATCH/res.jsonl --jobs 8
    python3 src/regen_check.py report --results SCRATCH/res.jsonl --out regen.txt
    python3 src/regen_check.py tree --results SCRATCH/res.jsonl --work SCRATCH

The coverage check can also be rerun from the archived verdicts (needs networkx and geng):

    python3 src/regen_check.py tree --results AUDIT/regen_2026-12-23.txt --work SCRATCH

An interrupted run resumes from the results file. Each concurrent cake_lpr needs up to about 4.3 GB of RAM. The new proofs were not archived, because CaDiCaL proofs are not bit-reproducible and a rerun regenerates and re-checks them in under an hour on 8 cores.
