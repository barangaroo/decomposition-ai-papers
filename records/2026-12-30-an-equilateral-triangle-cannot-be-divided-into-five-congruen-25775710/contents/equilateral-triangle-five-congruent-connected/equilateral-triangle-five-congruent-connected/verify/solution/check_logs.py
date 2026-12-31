"""Check the logs written by full_replay.py against the manifests.

    python3 -B check_logs.py ../../logs/full

Checks that the run contained exactly the jobs of full_replay.py, each
with exit status 0 and the right command; that for every certificate of
G, H and I both programs printed the counts recorded in the manifests;
and that the three whole-tree checks together cover all 65,700 roots.
This reads logs; it does not repeat the computation.
"""

import json
import re
import sys
from pathlib import Path

import full_replay as fr

if not __debug__:
    raise RuntimeError("Verification requires assertions")


# Lines each auxiliary job must print (counts quoted in the paper).
EXPECT = {
    "mirror": ["Covered 3660 pairs in 3663 boxes. Translation cuts 259736, maximum tree depth 24.",
               "Strict conditions 12822498, vertex comparisons 151354668."],
    "mirror-second": ["14400 ordered pairs, 3663 boxes, 259736 cuts, depth 24, 263399 leaves, "
                      "3472384 vertex witnesses, 24631054 exact inequalities"],
    "tangent": ["check full tangent roots 12 leaves 253082 vertex_tests 54685387 cuts 253070 empty 0 depth 98",
                "audit full tangent roots 12 leaves 253082 vertex_tests 54685387 cuts 253070 empty 0 depth 98"],
    "coupled": ["check one tangent roots 1 leaves 271885 vertex_tests 61135538 cuts 271884 empty 0 depth 110",
                "audit one tangent roots 1 leaves 271885 vertex_tests 61135538 cuts 271884 empty 0 depth 110"],
    "extreme": ["tangent Roots 12 leaves 253082 vertices 54685387 corner_pairs 632882887 largest 20 margin 507 attempts 83434858",
                "coupled Roots 1 leaves 271885 vertices 61135538 corner_pairs 834526704 largest 20 margin 3748 attempts 90364688"],
    "shifts": ["12 roots with L, 52766 uses, 2336300 vertices, minimum slack at least 2482882 / 10^12"],
    "direct": ["tangent 12 trees 23244 positive-scale tests {('T', 1): 21680, ('W', 1): 1538, ('W', 2): 26}",
               "coupled 1 trees 1802 positive-scale tests {('T', 1): 1418, ('W', 1): 372, ('W', 2): 12}"],
    "spot": ["33 paths, 9624 terminal endpoint tests passed"],
    "bernstein": ["33 paths, 1313 vertices, 253983 restriction tests, 109188 terminal coefficient tests"],
    "bernstein-long": ["31 paths, 1340 vertices, 209988 restriction tests, 1364746 terminal coefficient tests"],
    "bernstein-alternatives": ["Both words pass on each of the twelve common paths [539, 62442, 189470, 191780]"],
    "control": ["5 congruent copies, 45 triangles, disjoint interiors and total determinant 900",
                "Five-copy control is disconnected and has interior on both sides of the mirror"],
    "constants": ["strip length, centroid and variance bounds passed"],
    "identities": ["peak dot products and small-chord inequalities"],
    "cyclic-identities": ["Five moment equations and the five displacement tests"],
    "short": ["Corner markings {'pair': 424, 'opposite': 24}",
              "Case split and root lists checked. This does not replay the trees."],
}


def main():
    logs = Path(sys.argv[1])
    jobs = {name: (path, args) for name, path, args, _ in fr.jobs()}
    status = {}
    for line in (logs / "driver.log").read_text().splitlines():
        m = re.match(r"^(\S+)\s+exit (-?\d+)\s+\d+ s$", line)
        if m:
            assert m.group(1) not in status
            status[m.group(1)] = int(m.group(2))
    assert set(status) == set(jobs), sorted(set(status) ^ set(jobs))
    assert all(code == 0 for code in status.values())
    for name, (path, args) in jobs.items():
        head = (logs / (name + ".log")).read_text().splitlines()[0]
        assert head == "$ python3 -B %s %s" % (path, " ".join(args)), (name, head)

    def both(name, key, counts):
        text = (logs / (name + ".log")).read_text().splitlines()
        a = [l for l in text if l.startswith("verify ")]
        b = [l for l in text if l.startswith("recheck ")]
        want = counts
        assert ("verify " + want) in a and ("recheck " + want) in b, (name, key)
        return {k: int(v) for k, v in zip(want.split()[2::2], want.split()[3::2])}

    turn = json.loads((fr.ROOT / "turn" / "streams.json").read_text())
    total = {}
    for n in fr.GROUPS:
        got = both("turn-%d" % n, "turn-%d" % n, turn["turn-%d" % n]["counts"])
        for k, v in got.items():
            total[k] = total.get(k, 0) + v
    print("Family I: %d groups, %d roots, %d terminal nodes, %d vertex tests; both programs report the manifest counts"
          % (len(fr.GROUPS), total["roots"], total["leaves"], total["vertex_tests"]))
    cover = json.loads((fr.ROOT / "cover" / "streams.json").read_text())
    gh = {}
    for key, label in (("cyclic", "G"), ("swap", "H")):
        got = both("cover", key, cover[key]["counts"])
        gh[label] = got
        print("Family %s: %d roots, %d terminal nodes, %d vertex tests; both programs report the manifest counts"
              % (label, got["roots"], got["leaves"], got["vertex_tests"]))
    for prog in ("arcs", "halves", "words"):
        tot = fr.totals(logs, prog)
        assert tot["roots"] == 65700 and tot["leaves"] == total["leaves"] + gh["G"]["leaves"] + gh["H"]["leaves"]
        print("%s: all %d roots and %d terminal nodes of G, H and I" % (prog, tot["roots"], tot["leaves"]))
    for name, want in EXPECT.items():
        lines = set((logs / (name + ".log")).read_text().splitlines())
        for line in want:
            assert line in lines, (name, line)
        print("%s: %s" % (name, want[-1][:150]))
    print("All %d jobs of the complete check passed, with the manifest counts for all %d certificates of G, H and I"
          % (len(jobs), len(fr.GROUPS) + 2))


if __name__ == "__main__":
    main()
