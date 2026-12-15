"""Independent root-type enumeration and coverage check (paper Sec. 3.4.1, 3.4.3, Table 6).

Own derivation: root system R/sqrt2 has rank r in [11,19] (Sec 3.2.2); components among
A_n (n>=1), D_n (n>=4), E6, E7, E8. E8 excluded (only minuscule weight 0 contradicts spanning)
and D_d, d>=11 excluded (Sec 3.4.1). We enumerate multisets and reproduce the first two columns
of Table 6 from scratch (this part needs no outside file).

The second part compares the enumeration with the type lists in the authors' two certificate files
plus the four exceptional types, and reproduces the third column of Table 6. Those files are NOT
shipped here (no open licence); they are read from an upstream checkout, see upstream_inputs.py.
Only the "type" field of each line is read. Without the checkout this part prints SKIPPED and the
script exits 77 (= not run); it never reports a pass for a comparison it did not make.

Usage: python coverage.py [--upstream DIR]
Exit status: 0 all checks passed; 1 a check failed; 77 enumeration passed but the comparison was skipped.
"""
import argparse
import json
import sys
from collections import Counter

ALL = [("A", n) for n in range(1, 25)] + [("D", n) for n in range(4, 25)] + [("E", 6), ("E", 7), ("E", 8)]

# Table 6 of the paper: rank -> (all types, allowed components, mixed certificate types)
TABLE6 = {11: (128, 124, 118), 12: (193, 185, 172), 13: (276, 263, 254), 14: (403, 380, 366), 15: (570, 533, 519),
          16: (815, 754, 735), 17: (1137, 1042, 1025), 18: (1599, 1449, 1422), 19: (2207, 1979, 1954)}


def allowed(c):
    t, n = c
    if t == "E":
        return n in (6, 7)
    if t == "D":
        return n <= 10
    return n <= 19


def multisets(comps, maxrank):
    comps = sorted(comps, key=lambda c: (c[1], c[0]))
    out = []

    def rec(i, rank, cur):
        if rank > 0:
            out.append(tuple(cur))
        for j in range(i, len(comps)):
            if rank + comps[j][1] <= maxrank:
                cur.append(comps[j])
                rec(j, rank + comps[j][1], cur)
                cur.pop()

    rec(0, 0, [])
    return out


def key(ms):
    return tuple(sorted(Counter(ms).items()))


def parse(s):
    out = []
    for p in s.split("+"):
        out.append((p[0], int(p[1:])))
    return key(out)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--upstream", default=None, help="path of the authors' repository checkout (see upstream_inputs.py)")
    a = ap.parse_args(argv)
    import upstream_inputs as ui

    ok = True
    allt = [m for m in multisets(ALL, 19) if sum(c[1] for c in m) >= 11]
    alw = [m for m in allt if all(allowed(c) for c in m)]
    rk = lambda m: sum(c[1] for c in m)
    A = {key(m) for m in alw}
    print("Part 1 (from scratch): rank | all | allowed")
    for r in range(11, 20):
        a_, b_ = sum(1 for m in allt if rk(m) == r), sum(1 for m in alw if rk(m) == r)
        print(r, a_, b_, "" if (a_, b_) == TABLE6[r][:2] else "MISMATCH vs Table 6")
        ok &= (a_, b_) == TABLE6[r][:2]
    print("totals: all %d allowed %d" % (len(allt), len(A)))
    ok &= len(allt) == 7328 and len(A) == 6709
    print("ENUMERATION", "PASS" if ok else "FAIL")
    if not ok:
        return 1

    exceptional = {key([("A", 1)] * 11), key([("A", 1)] * 12), key([("A", 1)] * 13), key([("A", 2)] * 7)}
    names = ["root19_all_mixed_certificates.jsonl", "root19_homogeneous_DE_recheck.jsonl"]
    try:
        with ui.upstream_files(names, a.upstream) as paths:
            mixed_lines = [json.loads(l)["type"] for l in paths[names[0]].read_text().splitlines() if l.strip()]
            hom_lines = [json.loads(l)["type"] for l in paths[names[1]].read_text().splitlines() if l.strip()]
    except ui.UpstreamMissing as e:
        print(f"SKIPPED: comparison with the authors' certificate type lists NOT RUN: {e}")
        print("COVERAGE NOT RUN (enumeration part passed; partition 6709 = 6565 + 140 + 4 was not checked)")
        return ui.SKIP_EXIT
    except ui.UpstreamMismatch as e:
        print(f"FAIL upstream input is not the audited file: {e}")
        print("COVERAGE FAIL")
        return 1
    mixed = {parse(s) for s in mixed_lines}
    hom = {parse(s) for s in hom_lines}
    print("Part 2 (against the authors' type lists)")
    print("certificate lines: mixed file %d (distinct types %d), complementary file %d (distinct %d)" % (len(mixed_lines), len(mixed), len(hom_lines), len(hom)))
    dup = [t for t, c in Counter(parse(s) for s in mixed_lines).items() if c > 1]
    print("types with >1 certificate in mixed file:", ["+".join(f"{a_}{b_}^{k}" for (a_, b_), k in t) for t in dup], [Counter(parse(s) for s in mixed_lines)[t] for t in dup])
    print("rank | mixed-cert types")
    for r in range(11, 20):
        c_ = sum(1 for t in mixed if sum(cc[1] * k for cc, k in t) == r)
        print(r, c_, "" if c_ == TABLE6[r][2] else "MISMATCH vs Table 6")
        ok &= c_ == TABLE6[r][2]
    ok &= mixed.isdisjoint(hom) and mixed.isdisjoint(exceptional) and hom.isdisjoint(exceptional)
    ok &= (mixed | hom | exceptional) == A
    ok &= len(mixed) == 6565 and len(hom) == 140
    homog = {key(m) for m in alw if len(set(m)) == 1}
    # Informational only (not part of the verdict): the 140-type file is "everything that is not mixed-with-an-A",
    # i.e. 40 single-type systems plus 100 multi-type systems without an A component.
    print("homogeneous allowed types:", len(homog), "; complementary file == homogeneous minus 4 exceptional:", hom == homog - exceptional, "(informational)")
    print("6709 = 6565 + 140 + 4 disjoint & complete:", ok)
    print("COVERAGE", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
