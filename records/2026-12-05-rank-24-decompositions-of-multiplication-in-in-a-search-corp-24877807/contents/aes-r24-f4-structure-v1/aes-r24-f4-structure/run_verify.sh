#!/usr/bin/env bash
# Re-run every check of this archive (standard-library Python 3, no network).
# Run from anywhere; about 7 min on one core of an Apple M5 Max.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs/rerun
echo "[0] sha256 of the 438 scheme files"
(cd data && shasum -a 256 -c SHA256SUMS.txt --quiet) && echo "data: 438 files OK"
echo "[1] F_4 partition verifier on all 438 scheme files (about 6 min)"
python3 -I verify/gate_f4_partition_verifier.py $(cat data/input_files.txt) > logs/rerun/gate_results.jsonl
python3 -I verify/gate_summarize.py logs/rerun/gate_results.jsonl > logs/rerun/gate_summary.json
cat logs/rerun/gate_summary.json
echo "[2] explicit F_16 isotopy certificates for the 9-term blocks (seconds)"
python3 -I verify/gate_isotopy_f16_check.py logs/rerun/gate_results.jsonl > logs/rerun/gate_isotopy_results.jsonl
tail -1 logs/rerun/gate_isotopy_results.jsonl
echo "[3] controls C1-C3"
python3 -I verify/gate_controls.py data/aes-field-exact-rank/lit/rank24_seed.json > logs/rerun/gate_controls_output.jsonl
cat logs/rerun/gate_controls_output.jsonl
echo "[4] block structure: cross-block spans meet only in 0; distinct sets of block tensors (seconds)"
python3 -I verify/block_structure.py logs/rerun/gate_results.jsonl > logs/rerun/block_structure.json
cat logs/rerun/block_structure.json
echo "[5] compare with archived results and assert the headline numbers"
python3 -I verify/check_expected.py
