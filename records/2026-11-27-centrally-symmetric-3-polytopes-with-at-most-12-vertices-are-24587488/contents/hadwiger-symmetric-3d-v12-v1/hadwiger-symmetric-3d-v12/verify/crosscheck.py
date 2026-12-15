#!/usr/bin/env python3
"""Compare the outputs of verifier V1 (Python) and verifier V2 (C++) on the benchmark suite.
Usage: crosscheck.py suite.json v1_results.json v2_results.json   (standard library only)"""
import json, sys

def main():
    suite = json.load(open(sys.argv[1]))["bodies"]
    r1 = json.load(open(sys.argv[2]))["results"]
    r2 = json.load(open(sys.argv[3]))["results"]
    assert len(r1) == len(r2) == len(suite), "result counts differ"
    common = ["id", "V", "F", "all_listed_extreme", "is_centrally_symmetric", "is_parallelepiped", "c"]
    sym = ["m_classes", "c_pm", "k_pairs", "max_class_cover", "link_edges_count", "nu_link", "alpha_link"]
    bad = 0
    for a, b in zip(r1, r2):
        keys = common + (sym if a["is_centrally_symmetric"] else [])
        for k in keys:
            if a[k] != b[k]:
                print("DISAGREEMENT", a["id"], k, a[k], b[k]); bad += 1
    if bad:
        sys.exit(1)
    snp = [a for a in r1 if a["is_centrally_symmetric"] and not a["is_parallelepiped"]]
    joint = {}
    for a in snp:
        key = "(c=%d,c_pm=%d)" % (a["c"], a["c_pm"])
        joint[key] = joint.get(key, 0) + 1
    exc = [a["id"] for a in snp if a["c_pm"] != 6 or a["c"] > 6]
    le12 = [a for a in snp if a["V"] <= 12]
    print("bodies: %d; symmetric non-parallelepipeds: %d (of these with <= 12 vertices: %d)"
          % (len(r1), len(snp), len(le12)))
    print("vertex counts:", sorted({a["V"] for a in snp}))
    print("joint values:", dict(sorted(joint.items())))
    print("symmetric non-parallelepipeds with c_pm != 6 or c > 6:", exc)
    if exc:
        sys.exit(1)
    print("CROSSCHECK PASS: V1 and V2 agree on all %d bodies" % len(r1))

if __name__ == "__main__":
    main()
