"""Test the small-turn trees by listing the vertices of the turn polytope."""

import argparse
import os
import resource
import shutil
import subprocess as sp
import tempfile
from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent
CLIP = "bb7393963315335f88f0b681f4eaf4b6745e3d2f3b7775b5c4d4361db52a5cca"
STREAMS = {
    "tangent": "3ba0d56de1f14f43eb2edb28b80167a66105deb7afef835a448567d9217e66db",
    "coupled": "a40e477ea6de5470e146973d1bc8fef27837bcb5cbd7fc0401928d81aff4477a",
}
EXPECTED = {0: (12, 253082, 54685387), 1: (1, 5819, 1160535), 2: (1, 271885, 61135538)}


def run(td, args):
    folder = HERE.parent / "tangent"
    clip, mark, _ = (folder / "check.cpp").read_bytes().partition(b"struct State {")
    assert mark and sha256(clip).hexdigest() == CLIP
    (td / "clip.hpp").write_bytes(clip)
    binary = td / "extreme"
    cxx = os.environ.get("CXX", shutil.which("clang++") or "c++")
    flags = [
        "-O3",
        "-std=c++20",
        "-Wno-unqualified-std-cast-call",
        "-I/opt/homebrew/include",
        "-I",
        str(td),
    ]
    if args.sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=undefined"]
    sp.run([cxx, *flags, HERE / "extreme.cpp", "-o", binary], check=True)
    for mode in [0, 2] if args.all else [1]:
        tree = "coupled" if mode == 2 else "tangent"
        data = sp.check_output(["zstd", "-qdc", HERE.parent / tree / "corner.zst"])
        assert sha256(data).hexdigest() == STREAMS[tree]
        if mode == 1:
            data = data[: data.index(b"\nR ") + 1]
        cmd = [binary, str(mode)]
        if args.mutate:
            cmd.append("--mutate")
        last = None
        with (td / "stream").open("w+b") as src:
            src.write(data)
            src.seek(0)
            with sp.Popen(cmd, stdin=src, stdout=sp.PIPE, text=True) as proc:
                for n, line in enumerate(proc.stdout, 1):
                    print(tree, line.strip(), flush=True)
                    parts = line.split()
                    assert parts[::2] == [
                        "Roots",
                        "leaves",
                        "vertices",
                        "corner_pairs",
                        "largest",
                        "margin",
                        "attempts",
                    ]
                    values = list(map(int, parts[1::2]))
                    assert values[0] == n and 0 < values[4] <= 20 and values[5] > 80
                    assert values[3] >= values[2] and values[6] >= values[2]
                    last = tuple(values[:3])
                assert proc.wait() == 0
        assert last == EXPECTED[mode]


if __name__ == "__main__":
    args = argparse.ArgumentParser(description=__doc__)
    action = args.add_mutually_exclusive_group()
    action.add_argument("--all", action="store_true")
    action.add_argument("--mutate", action="store_true")
    args.add_argument("--sanitize", action="store_true")
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with tempfile.TemporaryDirectory() as temp:
        run(Path(temp), args.parse_args())
