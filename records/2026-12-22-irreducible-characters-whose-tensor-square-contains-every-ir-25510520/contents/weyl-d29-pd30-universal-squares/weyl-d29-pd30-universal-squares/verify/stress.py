"""Stress file (tries to break the result). Standard-library Python, exact arithmetic only.

1. Independent recomputation
   a. brute_bn.py: for B_4, B_5 and B_6, all 2^n n! group elements are enumerated, every irreducible
      character is built from scratch and orthonormality asserted; then <(chi^(a,b))^2, chi^(g,d)> from
      the group is compared with ref_classsum for every (a,b) with a, b nonempty: 1,748 targets with a
      printed value are compared, and the 2,039 targets the program does not print (|delta| odd or
      |delta| > 2 min(|a|,|b|)) are checked to have multiplicity 0 from the group.
   b. test_lr.py: the Littlewood-Richardson tableau enumeration used by the equation-(1) route agrees
      with character inner products for every shape of sizes 1 to 9.
   c. For both D_29 pairs, the degree identity sum M * chi^(gamma,delta)(1) = chi^(alpha,beta)(1)^2 over all
      shipped values, with degrees from the hook length formula (suggested by an AI-model reviewer).
   (formula1_sample.py, a separate replay, is the second route on the D29/PD30 values.)
2. Boundary and excluded cases
   - D_7 witness ((2,1),(2,2)) passes on all 55 targets (smallest case of the family in the earlier paper).
   - D_13 pair ((3,2,1),(4,1,1,1)) fails at exactly 4 targets (control of the earlier paper).
   - The author's C++ program (verify/author_programs/mackey_next.cpp, not relied on) exits 1 when a case it
     expects to pass fails (the D_13 pair) and when asked for an unknown case.
   - D_11: the witness ((3,1,1),(3,2,1)) passes; replacing beta by (4,1,1) (alpha plus an off-diagonal
     box, beta not self-conjugate) must fail, as Theorem 4 of the earlier paper says.
   - The count of irreducibles used by check.py is recomputed for small n against a direct count.
3. Mutations (each must be rejected)
   - five source mutations of ref_classsum.cpp, each compiled and run against brute force on B_4, then B_5,
     then on the D_7 witness: four are rejected on B_4, the dropped class-size factor (which agrees with
     brute force on B_4 and B_5, where j <= 2) by the program's own divisibility check on D_7;
   - corrupted parsed output of a D_7 run fed to a local copy of check.validate's target-set, count, TOTAL
     and positivity assertions: a multiplicity set to 0 (TOTAL adjusted), a target dropped, a target added,
     a wrong exit code, a wrong TOTAL; and two corrupted outputs fed to check.validate itself;
   - an empty and a one-row value file, which formula1_sample.load must refuse;
   - corrupted shape conditions (non-self-conjugate beta, off-diagonal box, |beta| odd for PD30);
   - a corrupted value file (one digit changed) against values.sha256;
   - a corrupted Littlewood-Richardson coefficient in the equation-(1) route;
   - one D29a value increased by one, against the degree identity.
4. python -O is refused by check.py, stress.py, formula1_sample.py and brute_bn.py.
"""
import check  # carries the __debug__ guard

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import gzip
import hashlib
import os
from math import comb, factorial
import subprocess
import sys
import tempfile
from pathlib import Path

import lr_route

HERE = Path(__file__).resolve().parent
MUTATIONS = 0


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError, KeyError, subprocess.CalledProcessError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted: {label}")


def run(binary, al, be, mj):
    return check.run_ref(binary, al, be, mj)


def independent_recomputation(binary):
    env = dict(os.environ, REF_BIN=str(binary))
    for n in (4, 5, 6):
        r = subprocess.run([sys.executable, "-B", str(HERE / "brute_bn.py"), str(n)], capture_output=True, text=True, env=env, cwd=HERE)
        assert r.returncode == 0, r.stdout + r.stderr
        print(r.stdout.strip().splitlines()[-1], flush=True)
    r = subprocess.run([sys.executable, "-B", str(HERE / "test_lr.py")], capture_output=True, text=True, cwd=HERE)
    assert r.returncode == 0 and "bad 0" in r.stdout, r.stdout + r.stderr
    print(r.stdout.strip(), flush=True)
    for name, al, be in (("D29a", (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1)), ("D29b", (5, 4, 2, 2, 1), (5, 4, 3, 2, 1))):
        vals = degree_identity(name, al, be)
        print(f"{name}: sum of M * degree over all {len(vals)} values = chi(1)^2 = {bn_degree(al, be) ** 2}", flush=True)


def hook_degree(lam):
    """f^lambda by the hook length formula (independent of the character tables)."""
    n = sum(lam)
    lt = [sum(1 for x in lam if x > i) for i in range(lam[0])] if lam else []
    prod = 1
    for i, row in enumerate(lam):
        for j in range(row):
            prod *= (row - j - 1) + (lt[j] - i - 1) + 1
    return factorial(n) // prod


def bn_degree(g, d):
    return comb(sum(g) + sum(d), sum(d)) * hook_degree(g) * hook_degree(d)


def degree_identity(name, al, be, vals=None):
    """D_29: sum over all targets of M * chi^(gamma,delta)(1) = chi^(alpha,beta)(1)^2 (targets with |delta| odd
    have M = 0, so the shipped D29 values cover every nonzero term)."""
    if vals is None:
        vals = []
        with gzip.open(HERE / "values" / f"{name}.val.gz", "rt") as fh:
            for line in fh:
                lhs, v = line[4:].split("=")
                _, rest = lhs.split(None, 1)
                g, d = rest.split("|")
                vals.append((tuple(map(int, g.split())), tuple(map(int, d.split())), int(v)))
    total = sum(m * bn_degree(g, d) for g, d, m in vals)
    assert total == bn_degree(al, be) ** 2, name
    return vals


def boundary_cases(binary):
    rc, out, _ = run(binary, (2, 1), (2, 2), 3)
    rows, total, _ = check.parse(out)
    assert rc == 0 and total[:2] == (55, 0) and len(rows) == 55 and min(rows.values()) >= 1
    rc, out, _ = run(binary, (3, 2, 1), (4, 1, 1, 1), 6)
    zeros = [l for l in out.splitlines() if l.startswith("ZERO")]
    assert rc == 1 and len(zeros) == 4, (rc, zeros)
    rc, out, _ = run(binary, (3, 1, 1), (3, 2, 1), 5)
    rows, total, _ = check.parse(out)
    assert rc == 0 and total[:2] == (376, 0)
    rc, out, _ = run(binary, (3, 1, 1), (4, 1, 1), 5)
    assert rc == 1 and "ZERO" in out
    # irreducible counts: D_{2m+1} has half as many irreducibles as B_{2m+1}; check the j-sum used by check.py
    for n in (5, 7, 9, 11):
        bip = sum(check.p(k) * check.p(n - k) for k in range(n + 1))
        jsum = sum(check.p(n - 2 * j) * check.p(2 * j) for j in range(n // 2 + 1))
        assert 2 * jsum == bip
    print("boundary cases passed: D7 55/55, D13 4 zeros, D11 witness passes, D11 off-diagonal beta fails", flush=True)


def author_program_failure_paths(tmp):
    """The author's C++ program (not relied on) must exit nonzero on a failing case and on an unknown case."""
    exe = str(Path(tmp) / "mackey_next")
    cxx = os.environ.get("CXX", "c++")
    subprocess.run([cxx, "-std=c++17", "-O2", str(HERE / "author_programs" / "mackey_next.cpp"), "-o", exe], check=True)
    r = subprocess.run([exe], capture_output=True, text=True, env={**os.environ, "NEXT": "D13x"})
    assert r.returncode == 1 and "RESULT D_13x FAILS: 4 target(s)" in r.stdout and "PASSED" not in r.stdout, (r.returncode, r.stdout)
    r = subprocess.run([exe], capture_output=True, text=True, env={**os.environ, "NEXT": "no-such-case"})
    assert r.returncode == 1 and "unknown NEXT value" in r.stderr and "PASSED" not in r.stdout, (r.returncode, r.stderr)
    print("author program failure paths: D13 control run as a pass exits 1; unknown case exits 1", flush=True)


SOURCE_MUTATIONS = [
    ("drop border-strip sign", "nx[nm]+= s?-kv.second:kv.second;", "nx[nm]+= kv.second;"),
    ("drop one class-size factor", "mpz_class v=T0->cs[r1]*T1->cs[r2]*T1->cs[r3]*T3->cs[r4];", "mpz_class v=T0->cs[r1]*T1->cs[r2]*T3->cs[r4];"),
    ("j! instead of (j!)^2 in the denominator", "Lden*=fj*fj;", "Lden*=fj;"),
    ("beta factor read at the wrong block", "int64_t y34=chi(TB,be,merge(T1->parts[r3],T3->parts[r4]));", "int64_t y34=chi(TB,be,merge(T1->parts[r2],T3->parts[r4]));"),
    ("delta evaluated on r3 u r3 instead of r2 u r3", "int kap=TD->idx.at(merge(T1->parts[r2],T1->parts[r3]));", "int kap=TD->idx.at(merge(T1->parts[r3],T1->parts[r3]));"),
]


def mutated_binary(tmp, old, new):
    src = (HERE / "ref_classsum.cpp").read_text()
    assert src.count(old) == 1, old
    p = Path(tmp) / "mut.cpp"
    p.write_text(src.replace(old, new))
    saved = check.HERE
    check.HERE = Path(tmp)
    try:
        (Path(tmp) / "ref_classsum.cpp").write_text(p.read_text())
        b = Path(tmp) / "b"
        b.mkdir(exist_ok=True)
        return check.compile_ref(b)
    finally:
        check.HERE = saved


def source_mutation_rejected(binary):
    env = dict(os.environ, REF_BIN=str(binary))
    for n in (4, 5):
        r = subprocess.run([sys.executable, "-B", str(HERE / "brute_bn.py"), str(n)], capture_output=True, text=True, env=env, cwd=HERE)
        assert r.returncode == 0, f"brute force rejects the mutated program on B_{n}"
    # the mutated program must also run the D7 witness cleanly (exit 0) to be accepted
    rc, out, _ = run(binary, (2, 1), (2, 2), 3)
    assert rc == 0


def mutations(binary, tmpdir):
    for label, old, new in SOURCE_MUTATIONS:
        with tempfile.TemporaryDirectory(dir=tmpdir) as t:
            mb = mutated_binary(t, old, new)  # outside must_fail: a mutant that does not compile stops the script
            assert Path(mb).exists()
            must_fail(f"source: {label}", lambda: source_mutation_rejected(mb))
    # checker logic on a small real output: the D_7 run, through a local copy of validate()'s assertions.
    rc, out, _ = run(binary, (2, 1), (2, 2), 3)
    rows, total, _ = check.parse(out)

    def v(rows_, total_, rc_=0):
        # the target-set, count, TOTAL and positivity assertions of check.validate, on the D7 target set
        # (check.validate's count via irreducible_count and its branching assertion are specific to D29/PD30)
        need = {(j, g, d) for j in range(4) for g in check.partitions(7 - 2 * j) for d in check.partitions(2 * j)}
        assert rc_ == 0
        assert set(rows_) == need
        assert total_[0] == len(need) and total_[1] == 0 and total_[2] == sum(rows_.values())
        assert all(x >= 1 for x in rows_.values())
    v(rows, total)  # the unmutated data passes
    k0 = next(iter(rows))
    must_fail("one multiplicity set to 0 (TOTAL adjusted)", lambda: v({**rows, k0: 0}, (total[0], 0, total[2] - rows[k0])))
    must_fail("one target dropped", lambda: v({k: x for k, x in rows.items() if k != k0}, total))
    must_fail("one target added", lambda: v({**rows, (9, (1,), (1,)): 1}, total))
    must_fail("nonzero exit code", lambda: v(rows, total, 1))
    must_fail("wrong TOTAL sum", lambda: v(rows, (total[0], 0, total[2] + 1)))
    # the real validate() on the real statement rejects an empty or truncated output
    must_fail("validate: empty output for D29", lambda: check.validate("D29", (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1), 14, 0, {}, None))
    must_fail("validate: exit code 1 for PD30", lambda: check.validate("PD30", (5, 4, 2, 2, 1), (6, 4, 2, 2, 1, 1), 7, 1, {}, None))
    # formula1_sample.py must refuse truncated value files
    import formula1_sample
    for label, payload in (("empty", b""), ("one row", gzip.decompress((HERE / "values" / "PD30c.val.gz").read_bytes()).split(b"\n")[0] + b"\n")):
        tdir = Path(tmpdir) / f"values_{label.replace(' ', '_')}"
        tdir.mkdir()
        for f in (HERE / "values").iterdir():
            (tdir / f.name).write_bytes(f.read_bytes())
        (tdir / "PD30c.val.gz").write_bytes(gzip.compress(payload))
        must_fail(f"formula1_sample: {label} value file", lambda: formula1_sample.load("PD30c", tdir))
    # shape conditions
    must_fail("D29 beta not self-conjugate", lambda: check.shape_conditions("D29", (6, 3, 2, 1, 1, 1), (7, 3, 2, 1, 1, 1)))
    must_fail("D29 beta = alpha plus an off-diagonal box", lambda: check.shape_conditions("D29", (6, 3, 2, 1, 1, 1), (6, 3, 2, 1, 1, 1, 1)))
    must_fail("PD30 |beta| odd", lambda: check.shape_conditions("PD30", (5, 4, 2, 2, 1, 1), (6, 4, 2, 2, 1)))
    must_fail("PD30 alpha = beta", lambda: check.shape_conditions("PD30", (5, 4, 2, 2, 1), (5, 4, 2, 2, 1)))
    # value file: change one digit, the digest must differ from values.sha256
    sums = dict(reversed(l.split()) for l in (HERE / "values" / "values.sha256").read_text().splitlines())
    data = gzip.decompress((HERE / "values" / "PD30a.val.gz").read_bytes()).decode()
    i = data.index("= ") + 2
    bad = data[:i] + str((int(data[i]) + 1) % 10) + data[i + 1:]

    def digest_ok(text):
        assert hashlib.sha256(text.encode()).hexdigest() == sums["PD30a.val"]
    digest_ok(data)
    must_fail("one digit of PD30a.val changed", lambda: digest_ok(bad))
    # equation-(1) route: corrupt one LR coefficient and it must disagree with the exact value
    al, be, ga, de = (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1), (1,), (28,)
    assert lr_route.M_formula1(al, be, ga, de) == 1
    orig = lr_route.skew_lr

    def corrupt(outer, inner):
        c = orig(outer, inner).copy()
        for k in c:
            c[k] += 1
        return c

    def run_corrupt():
        lr_route.skew_lr = corrupt
        try:
            assert lr_route.M_formula1(al, be, ga, de) == 1
        finally:
            lr_route.skew_lr = orig
    must_fail("LR coefficients increased by one", run_corrupt)
    # degree identity: one D29a value increased by one must break it
    al, be = (6, 3, 2, 1, 1, 1), (6, 3, 3, 1, 1, 1)
    vals = degree_identity("D29a", al, be)
    g, d, m = vals[12345]
    must_fail("one D29a value increased by one (degree identity)", lambda: degree_identity("D29a", al, be, vals[:12345] + [(g, d, m + 1)] + vals[12346:]))


def optimized_python_refused():
    for f in ("check.py", "stress.py", "formula1_sample.py", "brute_bn.py"):
        r = subprocess.run([sys.executable, "-B", "-O", str(HERE / f)], capture_output=True, text=True, cwd=HERE)
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, f


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        binary = check.compile_ref(tmp)
        independent_recomputation(binary)
        boundary_cases(binary)
        author_program_failure_paths(tmp)
        mutations(binary, tmp)
    optimized_python_refused()
    assert MUTATIONS == 21, MUTATIONS
    print(f"stress passed: brute force B4-B6, LR <= 9, boundary cases, {MUTATIONS} mutations, -O refused")
