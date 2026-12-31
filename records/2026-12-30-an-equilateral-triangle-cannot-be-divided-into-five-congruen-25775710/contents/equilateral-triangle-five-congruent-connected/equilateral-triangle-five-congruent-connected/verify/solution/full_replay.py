"""Run every complete check of the finite part, several at a time.

Each command below is one of those listed in REPLAY.md. The three
programs that read whole trees (arcs, halves, words) run once per stream
with --keys; afterwards their per-stream totals are added and the number
of roots is compared with the 65,700 required by --all. Each job writes
its own log. The run succeeds only if every job exits with status 0.

    python3 -B full_replay.py --jobs 8 --logs ../logs/full
"""

import argparse
import ast
import json
import os
import subprocess as sp
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions")

ROOT = Path(__file__).resolve().parent.parent
GROUPS = (*range(6), *range(36, 42))
STREAMS = ("cyclic", "swap", *("turn-" + str(n) for n in GROUPS))


def leaves(key):
    folder = "turn" if key.startswith("turn") else "cover"
    data = json.loads((ROOT / folder / "streams.json").read_text())
    return int(data[key]["counts"].split()[5])


def jobs():
    out = []
    # Two exact programs on every tree (largest first).
    for n in sorted(GROUPS, key=lambda n: -leaves("turn-" + str(n))):
        out.append(("turn-%d" % n, "turn/verify.py", ["--group", str(n)], leaves("turn-" + str(n))))
    out.append(("cover", "cover/verify.py", ["--full"], leaves("cyclic") + leaves("swap")))
    # The three whole-tree supplementary checks, one stream at a time.
    for prog in ("words", "halves", "arcs"):
        extra = ["--sanitize"] if prog == "arcs" else []
        for key in sorted(STREAMS, key=lambda k: -leaves(k)):
            out.append((prog + "-" + key, "solution/%s.py" % prog, ["--keys", key, *extra], leaves(key) // 2))
    small = [
        ("tangent", "tangent/verify.py", ["--full"]),
        ("coupled", "coupled/verify.py", ["--full"]),
        ("extreme", "solution/extreme.py", ["--all"]),
        ("shifts", "solution/shifts.py", []),
        ("mirror", "mirror/replay.py", []),
        ("mirror-second", "mirror/replay.py", ["--second"]),
        ("direct", "solution/direct.py", ["--all"]),
        ("spot", "solution/spot.py", ["--all"]),
        ("bernstein", "solution/bernstein.py", ["--all"]),
        ("bernstein-long", "solution/bernstein.py", ["--long"]),
        ("bernstein-alternatives", "solution/bernstein.py", ["--alternatives"]),
        ("control", "solution/control.py", []),
        ("constants", "angles/constants.py", []),
        ("identities", "rotation/identities.py", []),
        ("cyclic-identities", "cyclic/verify.py", []),
        ("short", "solution/verify.py", []),
    ]
    weight = {"extreme": 10**7, "shifts": 6 * 10**6, "tangent": 4 * 10**6, "coupled": 4 * 10**6}
    out += [(n, p, a, weight.get(n, 0)) for n, p, a in small]
    return sorted(out, key=lambda j: -j[3])


def run(job, logs):
    name, path, args, _ = job
    start = time.time()
    log = logs / (name + ".log")
    with log.open("w") as f:
        f.write("$ python3 -B %s %s\n" % (path, " ".join(args)))
        f.flush()
        proc = sp.run([sys.executable, "-B", str(ROOT / path), *args],
                      cwd=(ROOT / path).parent, stdout=f, stderr=sp.STDOUT)
    secs = time.time() - start
    print("%-28s exit %d  %8.0f s" % (name, proc.returncode, secs), flush=True)
    return name, proc.returncode, secs


def totals(logs, prog):
    tot = {}
    for key in STREAMS:
        lines = (logs / ("%s-%s.log" % (prog, key))).read_text().splitlines()
        last = [l for l in lines if l.startswith("Total ")]
        assert len(last) == 1, (prog, key)
        for k, v in ast.literal_eval(last[0][6:]).items():
            tot[k] = tot.get(k, 0) + v
    return tot


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    cli.add_argument("--logs", type=Path, default=ROOT / "logs" / "full")
    cli.add_argument("--list", action="store_true")
    args = cli.parse_args()
    todo = jobs()
    if args.list:
        for name, path, a, _ in todo:
            print(name, "python3 -B", path, *a)
        return
    args.logs.mkdir(parents=True, exist_ok=True)
    start = time.time()
    with ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda j: run(j, args.logs), todo))
    failed = [n for n, code, _ in results if code]
    assert not failed, failed
    for prog in ("arcs", "halves", "words"):
        tot = totals(args.logs, prog)
        assert tot["roots"] == 65700, (prog, tot["roots"])
        print(prog, "total over all streams", tot, flush=True)
    for n in GROUPS:
        text = (args.logs / ("turn-%d.log" % n)).read_text().splitlines()
        a = [l for l in text if l.startswith("verify group")]
        b = [l for l in text if l.startswith("recheck group")]
        assert len(a) == len(b) == 1 and a[0].split(None, 1)[1] == b[0].split(None, 1)[1]
    cpu = sum(s for _, _, s in results)
    print("All %d jobs passed; wall %.0f s, summed job time %.0f s"
          % (len(results), time.time() - start, cpu), flush=True)


if __name__ == "__main__":
    main()
