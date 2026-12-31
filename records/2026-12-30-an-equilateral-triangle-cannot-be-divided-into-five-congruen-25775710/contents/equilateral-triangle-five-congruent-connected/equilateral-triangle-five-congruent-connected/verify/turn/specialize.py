"""Specialize the shared covering programs to the extended small-angle lemma."""

from hashlib import sha256
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
COMMON = HERE.parent / "cover"

# These edits affect the rule L only. In group (36,23,60), use bounds
# 14000/10^6 and 143/1000. In the other groups keep 13500/10^6 and 180/1000.
# The rule itself requires index 36. Every generated word undergoes both checks.
EDITS = {
    "motion.hpp": [
        ("size == 180", "size == (cap == 14000 ? 143 : 180)"),
    ],
    "verify.cpp": [
        ("g.corner(cap)", "g.corner(cap, cap == 14000 ? 143 : 180)"),
    ],
    "recheck.cpp": [
        ("-L(Z(B) * 141 / 50)", "-L(Z(B) * (cap == 14000 ? 2857 : 2820) / 1000)"),
    ],
    "generate.cpp": [
        ("geom.corner(cap, 180)", "geom.corner(cap, cap == 14000 ? 143 : 180)"),
    ],
}
INPUTS = {
    "generate.cpp": "8decbfb71db0bf64d7995e63662b33508e5b31cf284cbfc0649da40cc976d9b1",
    "recheck.cpp": "d43ff3d635386315ddc1d2c537e31b81101092ac203f6659542857256af8e02d",
    "verify.cpp": "cfe0da4fc57f025b9cb39a20debf16a88a0bcd59d4ab583c8fa0f3959a33c9f8",
    "extend.hpp": "1f5439046eddafee24ded8c34be3dbd4bb07c4ebf942ca513c90d4ec93481616",
    "motion.hpp": "b6972ea87679e2bba495f167b7a9739366afb7a602bfa98b7ccf3895d856541d",
    "polytope.hpp": "9ecbbf6d9527c937ab422785d3797c49ed48d186c23e1d31ad367fd7b316d8f1",
    "probe.hpp": "446f0006c5bfdece0e831bd8745c7c81bd62159d7521fee30aa59eabbd1a05e9",
    "vertices.hpp": "7b705c4af8d8e40804315a060e94dca9c3305203d1b6ddd600bdd99b6f2cc937",
}


def install(folder):
    for name, digest in INPUTS.items():
        data = (COMMON / name).read_bytes()
        assert sha256(data).hexdigest() == digest
        src = data.decode()
        if name in EDITS:
            for old, new in [("? 7000 : 13500", "? 14000 : 13500"), *EDITS[name]]:
                assert src.count(old) == 1
                src = src.replace(old, new)
        (Path(folder) / name).write_text(src)
