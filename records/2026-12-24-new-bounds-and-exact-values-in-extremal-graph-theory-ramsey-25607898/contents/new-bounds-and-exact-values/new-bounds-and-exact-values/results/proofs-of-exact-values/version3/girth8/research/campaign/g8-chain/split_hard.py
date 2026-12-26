#!/usr/bin/env python3
"""pairs/hard.csv (written by hard_pairs.py) -> pairs/hard_m_n_e.csv, one file per cell, so that a new row changes the pin of its own cell only."""
import csv, collections, os
H = os.path.dirname(os.path.abspath(__file__)) + "/pairs/"; G = collections.defaultdict(list); R = list(csv.reader(open(H + "hard.csv")))
for r in R[1:]: G[tuple(r[:3])].append(r)
for k, v in G.items(): csv.writer(open(H + "hard_%s_%s_%s.csv" % k, "w", newline=""), lineterminator="\n").writerows([R[0]] + v); print(k, len(v))
