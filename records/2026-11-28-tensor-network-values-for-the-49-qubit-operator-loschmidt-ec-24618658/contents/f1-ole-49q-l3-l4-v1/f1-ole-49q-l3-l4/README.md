# Tensor-network values for the 49-qubit operator Loschmidt echo at L = 3 and L = 4

Computational result, not refereed. See `paper/` for the note.

| depth | value | digits | arithmetic |
|---|---|---|---|
| L = 3 (tracker instance `operator_loschmidt_echo_49x648`) | 0.8224883181962013 | agrees with the 12 digits posted in tracker issue #256 | complex128 |
| L = 4 (built from the tracker files) | 0.7312233080 and 0.7312231416 from two contraction trees | 6 | complex64 |

## Verify without a GPU (standard library, a few seconds)

    python3 -I verify/check_l4_circuit.py data/tracker
    python3 -I verify/check_sums.py data

Expected output: `logs/verify_log.txt` (both end in `RESULT: ALL PASS`).
The first checks, on raw text, that the L = 4 circuit is the tracker family at depth 4.
The second re-adds the stored per-slice sums and compares with the logged values.
Neither recomputes a contraction.

## Recompute (GPU)

Needs Python 3, numpy, opt_einsum, cotengra 0.8.4, cupy 14 and cuTENSOR (`code/gpu_setup.sh`), 40 GB of GPU memory.

    export F1_QAT_DIR=data/tracker F1_TREES=data/trees F1_GB_OUT=out
    python code/gate_b_gpu.py l3
    python code/gate_b_gpu.py run4 L4_s1_search-then-slice_cap30.tree.pkl c64 s1cap30    # 0.85 h on one A100
    python code/gate_b_gpu.py run4 L4_s4_search-then-slice_cap30.tree.pkl c64 s4cap30    # 2.72 h on one A100

## Contents

- `code/ole_engine.py` parser, echo construction, simplifier, network builder. `code/gate_a_search.py` path search. `code/gate_b_gpu.py` GPU contraction.
- `data/tracker/` the two tracker circuit files (unmodified). `data/trees/` saved contraction trees (Python pickles: load only if you trust this archive; they hold a path, sliced indices and size dictionary).
- `data/gate_a_results.jsonl`, `data/gate_b_results.jsonl` every search and run record. `data/*.partials.json` one complex number per slice.
- `logs/` run logs and the verifier log.

## What this does not show

- No value for L = 5 or L = 6. L = 6 is the other 49-qubit instance the tracker lists.
- L = 4 is single precision only; no complex128 run.
- Both L = 4 trees use the same simplifier and executor.
- The L = 3 reference (issue #256) is another classical submission, not a value the tracker has marked verified.
