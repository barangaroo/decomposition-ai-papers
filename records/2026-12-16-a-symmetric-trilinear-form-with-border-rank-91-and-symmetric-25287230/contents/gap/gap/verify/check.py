"""Exact calculations for the candidate cubic, from the table of mirrors."""
if not __debug__:
    raise RuntimeError("Verification requires assertions.")

from hashlib import sha256
from pathlib import Path
import block
import core
import curve
import data
import finite
import scalars


def check():
    src = Path(__file__).with_name("rows.txt").read_bytes()
    assert sha256(src).hexdigest() == "554b6b6164c19005f2b9575aa1def9947e30b1335d426beec65ed907e66947d9"
    for m in [data, block, core, curve, scalars, finite]:
        m.check()
    print("All rational and residue-field assertions in the first calculation hold.")


if __name__ == "__main__":
    check()
