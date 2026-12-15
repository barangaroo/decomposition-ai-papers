"""Exact, solver-free verifier for the Stage-A certificates (arXiv:2611.34855, Section 3.4).

Standard library only: no numpy, no scipy, no float decides anything. For every one of the 6,705
non-exceptional root types enumerated from scratch, this script

  * rebuilds the relaxation rows from stageA_model / stageA_rows,
  * re-adds the tangent rows listed in the certificate (any rational g gives a valid row),
  * checks in Fraction arithmetic that the stored multipliers y satisfy
        y >= 0,
        (y^T A)_s >= 0 on every epigraph column s_B (these variables are only bounded below by 0),
        y^T b < 73 * min(0, min_j (y^T A)_j),
    which proves the system A x <= b, x >= 0 has no solution (every feasible x has sum_j x_j <= 73,
    because sum_j m_j x_j = 73 and every multiplicity m_j >= 1);
  * for a type whose certificate says "empty", confirms the rebuilt model has zero columns
    (then sum m x = 73 cannot hold);
  * for a c = 1 type, confirms the stored branch list equals the rebuilt list of rational square
    classes and checks every branch;
  * confirms the set of certified types equals the enumerated set (missing 0, extra 0, no duplicates).

Nothing stored in a certificate file is trusted: no "ok" flag is read. Exit status 0 only if every
check passes; any failure (including an unreadable, truncated or fabricated file) exits 1.

Usage: python stageA_verify.py [--certs DIR] [--jobs N] [--per-slot]
"""
import argparse
import glob
import gzip
import json
import multiprocessing
import os
import re
import sys
import time
import zlib
from fractions import Fraction as Fr
from pathlib import Path

from stageA_rows import (ENERGY_ID, TANGENT_PREFIX, VARIANT_GROUPED, VARIANT_PER_SLOT, Model, parse_type,
                         rtype_str, square_classes, stage_a_types, type_rank)

HERE = Path(__file__).resolve().parent
FORMAT = 1
_FRAC = re.compile(r"-?[0-9]+(/[0-9]+)?\Z")


class CertError(Exception):
    """A certificate failed an exact check."""


def frac(s, what):
    """Parse an exact fraction string 'p' or 'p/q'. Floats and other JSON types are refused."""
    if not isinstance(s, str) or not _FRAC.match(s):
        raise CertError(f"{what}: not an exact fraction string: {s!r}")
    try:
        return Fr(s)
    except (ValueError, ZeroDivisionError) as e:
        raise CertError(f"{what}: bad fraction {s!r} ({e})")


def check_farkas(M, cert):
    """Exact Farkas test of one certificate against the rebuilt model M. Raises CertError on failure."""
    if M.n == 0:
        raise CertError("certificate kind is 'farkas' but the rebuilt model has zero columns")
    if cert.get("n") != M.n:
        raise CertError(f"column count mismatch: certificate says {cert.get('n')!r}, rebuilt model has {M.n}")
    if any(m < 1 for m in M.m):
        raise CertError("a column has multiplicity < 1, so sum x <= 73 would not follow from sum m x = 73")
    tangents = cert.get("tangents")
    if not isinstance(tangents, list):
        raise CertError("'tangents' is missing or not a list")
    y = cert.get("y")
    if not isinstance(y, dict) or not y:
        raise CertError("'y' is missing, empty or not an object")
    agg = [Fr(0)] * M.n          # (y^T A)_j on the label-count columns x_j
    epi = [Fr(0)] * M.nb         # (y^T A)_s on the epigraph columns s_B
    yb = Fr(0)                   # y^T b
    for rid, vstr in y.items():
        v = frac(vstr, f"multiplier of row {rid!r}")
        if v < 0:
            raise CertError(f"negative multiplier {v} on row {rid!r}")
        if v == 0:
            continue
        if rid == ENERGY_ID:
            row = M.energy_row()
        elif rid.startswith(TANGENT_PREFIX):
            idx = rid[len(TANGENT_PREFIX):]
            if not idx.isdigit() or int(idx) >= len(tangents):
                raise CertError(f"row id {rid!r} does not index the certificate's tangent list")
            entry = tangents[int(idx)]
            if (not isinstance(entry, list) or len(entry) != 2 or isinstance(entry[0], bool)
                    or not isinstance(entry[0], int) or not 0 <= entry[0] < M.nb):
                raise CertError(f"bad tangent entry {entry!r}")
            row = M.tangent_row(entry[0], frac(entry[1], f"tangent parameter of {rid!r}"))
        elif rid in M.row_index:
            row = M.rows[M.row_index[rid]]
        else:
            raise CertError(f"unknown row id {rid!r} (not a row of the rebuilt model)")
        _, coef, scoef, rhs = row
        yb += v * rhs
        for j, a in enumerate(coef):
            if a:
                agg[j] += v * a
        for bi, a in scoef.items():
            epi[bi] += v * a
    for bi, a in enumerate(epi):
        if a < 0:
            raise CertError(f"negative aggregate coefficient {a} on epigraph column of block {bi}")
    lo = min([Fr(0)] + agg)
    if not yb < 73 * lo:
        raise CertError(f"Farkas inequality fails: y^T b = {yb} is not < 73*min(0, min_j (y^T A)_j) = {73 * lo}")


def check_cert(M, cert):
    """Check one certificate (a whole c != 1 type, or one square-class branch). Returns its kind."""
    if not isinstance(cert, dict):
        raise CertError("no certificate object")
    kind = cert.get("kind")
    if kind == "empty":
        if M.n != 0:
            raise CertError(f"certificate says zero columns but the rebuilt model has {M.n}")
        return "empty"
    if kind == "farkas":
        check_farkas(M, cert)
        return "farkas"
    raise CertError(f"no certificate (kind={kind!r}, reason={cert.get('reason')!r})")


def check_type(type_str, rec, per_slot=False):
    """Check the record of one root type. Returns (category, number of branches, number of empty branches)."""
    rtype = parse_type(type_str)
    variant = VARIANT_PER_SLOT if per_slot else VARIANT_GROUPED
    if rec.get("format") != FORMAT:
        raise CertError(f"unsupported certificate format {rec.get('format')!r}")
    if rec.get("variant") != variant:
        raise CertError(f"certificate was made for row variant {rec.get('variant')!r}, verifier is using {variant!r}")
    c = 19 - type_rank(rtype)
    if rec.get("c") != c:
        raise CertError(f"record says c = {rec.get('c')!r}, the type has c = {c}")
    if c == 1:
        if "cert" in rec:
            raise CertError("c = 1 type must be certified branch by branch, found an unbranched certificate")
        classes = square_classes(rtype)
        branches = rec.get("branches")
        if not isinstance(branches, list):
            raise CertError("c = 1 type without a branch list")
        stored = [b.get("sq_cls") if isinstance(b, dict) else None for b in branches]
        if any(isinstance(s, bool) or not isinstance(s, int) for s in stored) or sorted(stored) != classes:
            raise CertError(f"branch list {stored} differs from the rebuilt square classes {classes}")
        n_empty = 0
        for b in branches:
            try:
                kind = check_cert(Model(rtype, sq_cls=b["sq_cls"], per_slot=per_slot), b.get("cert"))
            except CertError as e:
                raise CertError(f"square class {b['sq_cls']}: {e}")
            n_empty += kind == "empty"
        return "branched", len(branches), n_empty
    if "branches" in rec:
        raise CertError(f"type has c = {c}, but the record is branched")
    kind = check_cert(Model(rtype, per_slot=per_slot), rec.get("cert"))
    return kind, 0, 0


def _worker(job):
    type_str, rec, per_slot = job
    try:
        return type_str, check_type(type_str, rec, per_slot), None
    except CertError as e:
        return type_str, None, str(e)
    except Exception as e:  # a malformed record must fail the run, never crash it into a silent pass
        return type_str, None, f"{type(e).__name__}: {e}"


def load_records(cert_dir):
    """Read every stageA_*.jsonl(.gz) file. Returns (records by type, list of file-level errors, files)."""
    files = sorted(glob.glob(str(Path(cert_dir) / "stageA_*.jsonl.gz")) + glob.glob(str(Path(cert_dir) / "stageA_*.jsonl")))
    recs, errors = {}, []
    for f in files:
        name = os.path.basename(f)
        try:
            opener = gzip.open if f.endswith(".gz") else open
            with opener(f, "rt", encoding="utf-8") as fh:
                for ln, line in enumerate(fh, 1):
                    if not line.strip():
                        continue
                    try:
                        rec = json.loads(line)
                    except json.JSONDecodeError as e:
                        errors.append(f"{name}:{ln}: not valid JSON ({e})")
                        continue
                    if not isinstance(rec, dict) or not isinstance(rec.get("type"), str):
                        errors.append(f"{name}:{ln}: record without a type")
                        continue
                    if rec["type"] in recs:
                        errors.append(f"{name}:{ln}: duplicate record for type {rec['type']}")
                        continue
                    recs[rec["type"]] = rec
        except (OSError, EOFError, zlib.error, UnicodeDecodeError) as e:
            errors.append(f"{name}: unreadable or truncated ({type(e).__name__}: {e})")
    return recs, errors, files


def main(argv=None):
    ap = argparse.ArgumentParser(description="Exact standard-library verifier for the d=19 Stage-A certificates.")
    ap.add_argument("--certs", default=str(HERE / "certs"), help="directory with stageA_*.jsonl.gz (default: certs/)")
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1), help="worker processes (default: min(8, cores))")
    ap.add_argument("--per-slot", action="store_true",
                    help="rebuild the rows with the paper-literal per-slot one-label rows (for certificates made by "
                         "stageA_lp.py --per-slot); three types then have no certificate and the run exits 1")
    a = ap.parse_args(argv)
    t0 = time.time()
    expected = [rtype_str(t) for t in stage_a_types()]
    expected_set = set(expected)
    failures = []
    if len(expected) != 6705 or len(expected_set) != 6705:
        failures.append(f"enumeration gives {len(expected)} types ({len(expected_set)} distinct), expected 6705")
    recs, file_errors, files = load_records(a.certs)
    failures += file_errors
    print(f"certificate directory: {a.certs}")
    print(f"certificate files: {len(files)}; records read: {len(recs)}; row variant: "
          f"{VARIANT_PER_SLOT if a.per_slot else VARIANT_GROUPED}")
    if not files:
        failures.append("no certificate files found")
    missing = sorted(expected_set - set(recs))
    extra = sorted(set(recs) - expected_set)
    jobs = [(t, recs[t], a.per_slot) for t in expected if t in recs]
    counts = {"farkas": 0, "empty": 0, "branched": 0}
    n_branches = n_empty_branches = 0
    bad = []
    if jobs:
        if a.jobs > 1:
            with multiprocessing.Pool(a.jobs) as pool:
                results = list(pool.imap_unordered(_worker, jobs, chunksize=16))
        else:
            results = [_worker(j) for j in jobs]
        for type_str, res, err in results:
            if err is not None:
                bad.append((type_str, err))
                continue
            cat, nb, ne = res
            counts[cat] += 1
            n_branches += nb
            n_empty_branches += ne
    bad.sort()
    verified = sum(counts.values())
    print(f"Enumerated: {len(expected)}, Certified and verified: {verified}, Missing: {len(missing)}, "
          f"Extra: {len(extra)}, Failed: {len(bad)}, File errors: {len(file_errors)}")
    print(f"  single exact Farkas certificate (c != 1):        {counts['farkas']}")
    print(f"  zero columns after filter (5), no variable left:  {counts['empty']}")
    print(f"  c = 1, certified branch by branch:                {counts['branched']}"
          f"  ({n_branches} branches: {n_branches - n_empty_branches} Farkas, {n_empty_branches} zero-column)")
    for t in missing[:10]:
        failures.append(f"missing certificate: {t}")
    if len(missing) > 10:
        failures.append(f"... and {len(missing) - 10} more missing")
    for t in extra[:10]:
        failures.append(f"record for a type that is not enumerated: {t}")
    if len(extra) > 10:
        failures.append(f"... and {len(extra) - 10} more extra")
    for t, err in bad[:10]:
        failures.append(f"{t}: {err}")
    if len(bad) > 10:
        failures.append(f"... and {len(bad) - 10} more failed types")
    for mod in ("numpy", "scipy"):
        if mod in sys.modules:
            failures.append(f"{mod} was imported during verification; this verifier must be standard-library only")
    print(f"verification time: {time.time() - t0:.1f}s with {a.jobs} worker process(es)")
    if failures or missing or extra or bad or verified != len(expected):
        for f in failures:
            print("FAIL " + f)
        print("STAGE A CERTIFICATES FAIL")
        return 1
    print(f"STAGE A CERTIFICATES PASS ({verified}/{len(expected)} types, exact arithmetic, no solver)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
