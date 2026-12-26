#!/usr/bin/env python3
"""Counts the second runs of scan/cnfs2731.csv by CNF hash over all ledgers.  Needs the commits below fetched.  Exit 0 only if all are repeated with rc 20 and s VERIFIED UNSAT."""
import csv, json, os, subprocess, sys
from collections import Counter
S = os.path.dirname(os.path.abspath(__file__)); G = "research/campaign/"
LED = [("bdea36bf", G + "g8-theory/second_runs/second_run_27_31.jsonl"), ("b431a80", G + "zar-sweep/g10/rerun2731_rows_2-4_3-18_4-5.jsonl"),
       ("655a634", G + "g10-e/second_runs/27_31_at_82_pair_2.5-3.16-4.6.jsonl")]
ok = {}
for c, p in LED:
    for l in subprocess.run(["git", "-C", S, "show", c + ":" + p], capture_output=True, text=True, check=True).stdout.splitlines():
        x = json.loads(l)
        if x["ok"] and x["rc"] == 20 and x["verdict"] == "s VERIFIED UNSAT": ok.setdefault(x["cnf_sha256"], {})[p.split("/")[2]] = x["proof_sha256"]
R = list(csv.DictReader(open(S + "/../scan/cnfs2731.csv"))); miss = [r for r in R if r["cnf_sha256"] not in ok]
print(len(R), "CNFs; repeated", len(R) - len(miss), "; identical proof", sum(r["proof_sha256"] in ok.get(r["cnf_sha256"], {}).values() for r in R))
print("by file and repeating thread:", dict(Counter((r["file"].split("/")[-1], *sorted(ok.get(r["cnf_sha256"], {"NONE": 0}))) for r in R)))
sys.exit(bool(miss))
