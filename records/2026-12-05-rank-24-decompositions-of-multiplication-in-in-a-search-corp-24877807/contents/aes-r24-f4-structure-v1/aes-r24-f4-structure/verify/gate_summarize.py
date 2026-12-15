#!/usr/bin/env python3
"""Aggregate gate_results.jsonl into the corpus-level verdict."""
import json, sys, os, collections
rows = [json.loads(l) for l in open(sys.argv[1])]
def group(f):
    p = f.split("aes-field-exact-rank/")[1]
    return os.path.dirname(p)
corpus_dirs = {"lit", "track_a_frob_sat", "track_a_flip/seeds_r24", "track_a_flip/seeds_r24_shattered",
               "track_a_flip/seeds_r24_deep", "track_a_flip/seeds_r24_hyper"}
out = {}
by = collections.defaultdict(collections.Counter)
uniq_corpus = {}
for r in rows:
    g = group(r["file"])
    key = (r["rank"], r.get("is_aes_0x11b"), r.get("full_256x256_check"), r.get("defines_field_256"), r.get("verdict"),
           r.get("max_disjoint_f4_triples"), r.get("num_max_packings"))
    by[g][str(key)] += 1
    if g in corpus_dirs and r["rank"] == 24 and r.get("is_aes_0x11b"):
        uniq_corpus.setdefault(r["multiset_sha"], []).append((g, r.get("verdict"), r.get("full_256x256_check")))
out["per_directory"] = {g: dict(c) for g, c in sorted(by.items())}
flip = {k: v for k, v in uniq_corpus.items() if any(g.startswith("track_a_flip") for g, _, _ in v)}
other = {k: v for k, v in uniq_corpus.items() if k not in flip}
out["corpus_unique_rank24_AES"] = len(uniq_corpus)
out["unique_flip"] = len(flip)
out["unique_lit_plus_C8"] = len(other)
out["unique_verdicts"] = dict(collections.Counter(v[0][1] for v in uniq_corpus.values()))
out["unique_flip_verdicts"] = dict(collections.Counter(v[0][1] for v in flip.values()))
out["all_full_checks_true"] = all(all(x[2] for x in v) for v in uniq_corpus.values())
out["verdict_consistent_across_duplicates"] = all(len(set(x[1] for x in v)) == 1 for v in uniq_corpus.values())
out["raw_files_in_corpus_rank24_AES"] = sum(len(v) for v in uniq_corpus.values())
print(json.dumps(out, indent=1))
