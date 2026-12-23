"""Second, independent exact-integer check of the D_29 candidates, using the
pure-Python implementation of the earlier release (coupled_mackey_bn_matrix) (exact integers, divisibility and
nonnegativity asserted for every multiplicity) instead of the C++ dual-prime code.
usage: python3 exact_py_check.py CASE PATH/TO/verify.py
Not part of the replay of this archive: it needs the earlier archive and takes about 9 min (D29a)."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys, time, importlib.util, pathlib
# verify.py of the earlier release (doi:10.5281/zenodo.25162507, archive folder verify/); give its path:
p = pathlib.Path(sys.argv[2])
spec = importlib.util.spec_from_file_location("ww", p); ww = importlib.util.module_from_spec(spec); spec.loader.exec_module(ww)
cases = {
    "D29a": ((6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1), 14),
    "D29b": ((5, 4, 2, 2, 1), (5, 4, 3, 2, 1), 14),
    "D27": ((7, 1, 1, 1, 1, 1, 1), (7, 2, 1, 1, 1, 1, 1), 13),
    "PD30a": ((5, 4, 2, 2, 1), (6, 4, 2, 2, 1, 1), 7),
}
a, b, mj = cases[sys.argv[1]]
t = time.time()
misses, pairs = ww.check_coupled_mackey_bn(a, b, mj)
print(sys.argv[1], "pairs", pairs, "misses", len(misses), misses[:5], f"{time.time()-t:.0f}s", flush=True)
sys.exit(0 if not misses else 1)
