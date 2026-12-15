#!/usr/bin/env python3
"""Compare a fresh run (logs/rerun/) with the archived results (results/) and assert the
headline numbers of the record. Standard library only. Run from the archive root."""
import json, sys

def jl(p):
    return [json.loads(l) for l in open(p)]

ok = True
def check(name, cond):
    global ok
    print(("PASS " if cond else "FAIL ") + name)
    ok = ok and cond

new = jl("logs/rerun/gate_results.jsonl")
old = jl("results/gate_results.jsonl")
check("per-file results identical to archived results/gate_results.jsonl (%d files)" % len(new), new == old)
s = json.load(open("logs/rerun/gate_summary.json"))
check("333 raw corpus files of rank 24 that give the AES product", s["raw_files_in_corpus_rank24_AES"] == 333)
check("322 distinct term multisets (317 flip + 5 lit/C8)", (s["corpus_unique_rank24_AES"], s["unique_flip"], s["unique_lit_plus_C8"]) == (322, 317, 5))
check("verdicts: 61 F4^8 + 261 F4^5 x F16", s["unique_verdicts"] == {"F4^8": 61, "F4^5 x F16": 261})
check("flip verdicts: 56 F4^8 + 261 F4^5 x F16", s["unique_flip_verdicts"] == {"F4^8": 56, "F4^5 x F16": 261})
check("all 256x256 product checks true", s["all_full_checks_true"])
check("same verdict on every copy of a scheme", s["verdict_consistent_across_duplicates"])
check("maximum packing unique in every file", all(r.get("num_max_packings") == 1 for r in new if "num_max_packings" in r))
rank24 = [r for r in new if r["rank"] == 24]
check("every rank-24 file (%d) has verdict F4^8 or F4^5 x F16" % len(rank24), all(r.get("verdict") in ("F4^8", "F4^5 x F16") for r in rank24))
other = [r for r in new if r["rank"] in (26, 27, 33, 34, 64) and r.get("verdict") != "F4^9"]
check("%d files of rank 26/27/33/34/64 have 0 F_4-bilinear (2,2,2) triples" % len(other), all(r.get("f4_bilinear_222_triples") == 0 for r in other))
iso = jl("logs/rerun/gate_isotopy_results.jsonl")
check("isotopy certificate F_16 for all F4^5 x F16 files", iso[-1]["summary"]["F4^5xF16_schemes"] == iso[-1]["summary"]["isotopy_to_F16_certified"] == 276)
check("isotopy output identical to archived", iso == jl("results/gate_isotopy_results.jsonl"))
ctl = jl("logs/rerun/gate_controls_output.jsonl")
check("controls C1, C2, C3 PASS", all(list(c.values())[0]["PASS"] for c in ctl))
check("controls output identical to archived", ctl == jl("results/gate_controls_output.jsonl"))
bs = json.load(open("logs/rerun/block_structure.json"))
check("block structure: 347 rank-24 files, cross-block spans trivial, no shared factors; 17 distinct block-tensor sets (15 F4^8, 2 F4^5 x F16) among 322 schemes",
      (bs["rank24_files_checked"], bs["corpus_distinct_schemes"], bs["distinct_block_tensor_sets"], bs["distinct_block_tensor_sets_by_verdict"])
      == (347, 322, 17, {"F4^5 x F16": 2, "F4^8": 15}))
check("block sums equal the GF(2^8) product in all 341 AES-basis rank-24 files",
      bs["aes_basis_files_block_sum_equals_GF256_product"] == 341)
check("block-tensor sets per source: lit 2, C8 3, flip 12 (10 F4^8 + 2 F4^5 x F16), no set in two sources",
      bs["distinct_block_tensor_sets_by_group_and_verdict"] == {"C8_sat F4^8": 3, "flip F4^5 x F16": 2, "flip F4^8": 10, "lit F4^8": 2})
check("block structure output identical to archived", bs == json.load(open("results/block_structure.json")))
print("ALL CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
