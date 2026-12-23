"""Main check: exact multiplicities <(chi^(alpha,beta))^2, chi^(gamma,delta)>_{B_n} for every target.

For each witness (alpha, beta) below, this script
  1. checks the shape conditions of the statement (self-conjugate pair differing by one diagonal box
     for D_29; |beta| even and alpha != beta for PD_30);
  2. compiles ref_classsum.cpp (GMP big integers, no modular arithmetic) and runs it with all values dumped;
  3. asserts that the program exits 0 and reports no zero, that the set of targets (j, gamma, delta) it
     printed is exactly the set the statement needs (built here from a separate partition generator),
     that the target count equals the count of irreducible characters of the group, and that every
     multiplicity is >= 1;
  4. asserts that the dumped values equal the shipped value files (values/*.val.gz) and their SHA-256.

ref_classsum.cpp itself asserts exact divisibility by (a-j)!(j!)^2(b-j)!, nonnegativity of every
multiplicity, and that every column of every symmetric-group character table it builds has squared norm
n!/(class size) (the column-norm case of orthogonality; distinct columns are not compared).
Needs a C++17 compiler and GMP (set CXX, GMP_PREFIX if they are not found). Standard-library Python.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import gzip
import hashlib
import os
import subprocess
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent

# name, group, alpha, beta, max_j
CASES = [
    ("D29a", "D29", (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1), 14),
    ("D29b", "D29", (5, 4, 2, 2, 1), (5, 4, 3, 2, 1), 14),
    ("PD30a", "PD30", (5, 4, 2, 2, 1), (6, 4, 2, 2, 1, 1), 7),
    ("PD30b", "PD30", (5, 4, 2, 2, 1), (5, 5, 2, 2, 2), 7),
    ("PD30c", "PD30", (6, 3, 2, 1, 1, 1), (6, 4, 2, 2, 1, 1), 7),
]


@lru_cache(maxsize=None)
def partitions(n, m=None):
    """All partitions of n with parts <= m, as tuples (recursive generator, independent of the C++)."""
    if m is None:
        m = n
    if n == 0:
        return ((),)
    out = []
    for f in range(min(n, m), 0, -1):
        for rest in partitions(n - f, f):
            out.append((f,) + rest)
    return tuple(out)


def p(n):
    return len(partitions(n))


def conjugate(lam):
    return tuple(sum(1 for x in lam if x > i) for i in range(lam[0] if lam else 0))


def diagonal_hooks(lam):
    """Principal hook lengths of a partition."""
    lt = conjugate(lam)
    return [lam[i] - i - 1 + lt[i] - i - 1 + 1 for i in range(len(lam)) if lam[i] > i]


def shape_conditions(group, alpha, beta):
    a, b = sum(alpha), sum(beta)
    assert alpha != beta, "restriction to D_n would split"
    if group == "D29":
        # Theorem 4 of the earlier paper: alpha = alpha^t |- 14, beta = beta^t |- 15, beta = alpha plus one diagonal box.
        assert (a, b) == (14, 15)
        assert conjugate(alpha) == alpha and conjugate(beta) == beta
        padded = alpha + (0,) * (len(beta) - len(alpha))
        diff = [(i, padded[i]) for i in range(len(beta)) if beta[i] != padded[i]]
        assert len(diff) == 1 and beta[diff[0][0]] == padded[diff[0][0]] + 1, "beta is not alpha plus one box"
        i, c = diff[0]
        assert i == c, "added box is not on the main diagonal"
        hooks = diagonal_hooks(alpha)
        assert sum(hooks) == 14 and all(h % 2 == 1 and h >= 3 for h in hooks) and len(set(hooks)) == len(hooks)
        return f"self-conjugate, diagonal hooks {hooks}"
    if group == "PD30":
        assert (a, b) == (14, 16)
        assert b % 2 == 0, "-I acts by (-1)^|beta|; must be +1"
        return "|beta| = 16 even, alpha != beta"
    raise ValueError(group)


def expected_targets(group, max_j):
    """Targets (j, gamma, delta) whose multiplicity the statement needs.
    D29: every (gamma, delta) with |delta| = 2j even, j = 0..14 (the irreducibles of D_29 = PB_29).
    PD30: every (gamma, delta) with |delta| = 2j <= 14, |gamma| = 30 - 2j (one representative of each
    central-trivial irreducible of PD_30)."""
    n = 29 if group == "D29" else 30
    assert max_j == (14 if group == "D29" else 7)
    return {(j, g, d) for j in range(max_j + 1) for g in partitions(n - 2 * j) for d in partitions(2 * j)}


def irreducible_count(group):
    """Number of irreducible characters of the group, counted from bipartitions (a different sum)."""
    if group == "D29":
        bip = sum(p(k) * p(29 - k) for k in range(30))      # Irr(B_29)
        assert bip % 2 == 0
        return bip // 2                                       # B_29 = D_29 x {+-I}
    even = sum(p(2 * k) * p(30 - 2 * k) for k in range(16))   # (gamma, delta) with both sizes even
    assert even % 2 == 0                                      # never gamma = delta, since 15 is odd
    return even // 2                                          # {(gamma,delta),(delta,gamma)} restrict equally


def branching_square(alpha, beta):
    """<Res^{S_{m+1}}_{S_m} chi^beta, chi^alpha>^2 by the branching rule (1 if alpha is beta minus a box)."""
    for i in range(len(beta)):
        lam = list(beta)
        lam[i] -= 1
        if (i + 1 < len(beta) and lam[i] < beta[i + 1]) or lam[i] < 0:
            continue
        if tuple(x for x in lam if x) == alpha:
            return 1
    return 0


def compile_ref(build_dir):
    cxx = os.environ.get("CXX", "c++")
    flags = []
    prefixes = [os.environ["GMP_PREFIX"]] if os.environ.get("GMP_PREFIX") else ["/opt/homebrew", "/usr/local"]
    for pre in prefixes:
        if Path(pre, "include", "gmpxx.h").exists():
            flags = [f"-I{pre}/include", f"-L{pre}/lib"]
            break
    out = Path(build_dir) / "ref_classsum"
    cmd = [cxx, "-std=c++17", "-O2", "-w", *flags, "-o", str(out), str(HERE / "ref_classsum.cpp"), "-lgmpxx", "-lgmp"]
    subprocess.run(cmd, check=True)
    return out


def run_ref(binary, alpha, beta, max_j):
    s = lambda t: ",".join(map(str, t))
    r = subprocess.run([str(binary), s(alpha), s(beta), str(max_j), "-2"], capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr


def parse(stdout):
    rows, total = {}, None
    val_lines = []
    for line in stdout.splitlines():
        if line.startswith("VAL "):
            lhs, v = line[4:].split("=")
            j, rest = lhs.split(None, 1)
            g, d = rest.split("|")
            key = (int(j), tuple(map(int, g.split())), tuple(map(int, d.split())))
            assert key not in rows, f"duplicate target {key}"
            rows[key] = int(v)
            val_lines.append(line)
        elif line.startswith("TOTAL"):
            f = dict(x.split("=") for x in line.split()[1:])
            total = (int(f["targets"]), int(f["zeros"]), int(f["summult"]))
        elif line.startswith("ZERO"):
            raise AssertionError(f"zero multiplicity reported: {line}")
    return rows, total, val_lines


def validate(group, alpha, beta, max_j, rc, rows, total):
    """Every assertion the statement needs, on parsed output. Raises AssertionError on any defect."""
    assert rc == 0, f"ref_classsum exit code {rc}"
    need = expected_targets(group, max_j)
    assert set(rows) == need, f"target set differs: {len(set(rows) ^ need)} keys"
    count = irreducible_count(group)
    assert len(rows) == count, (len(rows), count)
    assert total is not None and total[0] == count and total[1] == 0
    assert total[2] == sum(rows.values()), "TOTAL sum differs from the dumped values"
    assert all(v >= 1 for v in rows.values()), "a multiplicity is < 1"
    if group == "D29":
        # Theorem 4 of the earlier paper, proof step 3: M_14(alpha, beta; (1), (28)) = <Res chi^beta, chi^alpha>^2 = 1.
        assert rows[(14, (1,), (28,))] == branching_square(alpha, beta) == 1
    return count, min(rows.values())


def values_digest(val_lines):
    return hashlib.sha256(("\n".join(val_lines) + "\n").encode()).hexdigest()


def shipped(name):
    sums = dict(reversed(l.split()) for l in (HERE / "values" / "values.sha256").read_text().splitlines())
    data = gzip.decompress((HERE / "values" / f"{name}.val.gz").read_bytes())
    assert hashlib.sha256(data).hexdigest() == sums[f"{name}.val"], f"{name}.val.gz does not match values.sha256"
    return sums[f"{name}.val"], data


def main(only=None):
    known = {c[0] for c in CASES}
    if only:
        unknown = sorted(set(only) - known)
        assert not unknown, f"unknown case(s) {unknown}; known: {sorted(known)}"
    with tempfile.TemporaryDirectory() as tmp:
        binary = compile_ref(tmp)
        for name, group, alpha, beta, max_j in CASES:
            if only and name not in only:
                continue
            shape = shape_conditions(group, alpha, beta)
            rc, out, err = run_ref(binary, alpha, beta, max_j)
            assert not err.strip(), err
            rows, total, val_lines = parse(out)
            count, mn = validate(group, alpha, beta, max_j, rc, rows, total)
            digest = values_digest(val_lines)
            ref_digest, data = shipped(name)
            assert digest == ref_digest and data.decode() == "\n".join(val_lines) + "\n", f"{name}: values differ from the shipped file"
            per_j_min = [min(v for (j, _, _), v in rows.items() if j == jj) for jj in range(max_j + 1)]
            print(f"{name}: {group} witness {alpha},{beta} ({shape}): {count} targets = |Irr|, "
                  f"every multiplicity >= 1, minimum {mn}, per-j minima {per_j_min}, values sha256 {digest[:16]}", flush=True)
    print("check passed: D29a, D29b, PD30a, PD30b, PD30c" if not only else f"check passed: {','.join(only)}")


if __name__ == "__main__":
    main(sys.argv[1:] or None)
