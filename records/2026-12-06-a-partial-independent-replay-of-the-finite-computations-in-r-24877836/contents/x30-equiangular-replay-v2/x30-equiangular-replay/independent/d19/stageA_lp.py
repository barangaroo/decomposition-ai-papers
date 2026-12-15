"""Stage-A certificate generator: for each allowed root type build OUR OWN relaxation (stageA_rows.py /
stageA_model.py), find tangent parameters and Farkas multipliers with an untrusted float LP oracle
(HiGHS via scipy), and write a certificate that stageA_verify.py re-checks exactly without any solver.

The floats decide nothing: a certificate is written only after the verifier's own exact Fraction test
(stageA_verify.check_cert) has accepted it. The authors' certificates are not used (their multipliers
index rows of their own matrix).

Certificate files: <out-dir>/stageA_<start>of<step>.jsonl.gz, one JSON record per root type:
  {"format": 1, "type": T, "variant": "grouped"|"per-slot", "c": c, "cert": CERT}            (c != 1)
  {"format": 1, "type": T, "variant": ..., "c": 1, "branches": [{"sq_cls": k, "cert": CERT}, ...]}
  CERT = {"kind": "farkas", "n": columns, "tangents": [[block, "g"], ...], "y": {row id: "p/q", ...}}
       | {"kind": "empty", "n": 0}                      (no column survives the filters; 0 = 73)
       | {"kind": "none", "reason": ...}                (NOT excluded; makes this script exit 1)
"tangents" lists every tangent row the oracle added, in order; "y" holds the nonzero multipliers as exact
fraction strings keyed by row identifier (static row name, "tangent:<index into tangents>", "energy").

Usage: python stageA_lp.py [--start I --step N] [--only T1,T2] [--limit K] [--out-dir DIR] [--per-slot]
Exit status: 0 if every selected type is excluded with an exactly verified certificate, 1 otherwise.
"""
import sys, os, io, gzip, json, time, argparse
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "pylib"))
import numpy as np
from scipy.optimize import linprog

from stageA_rows import (ENERGY_ID, TANGENT_PREFIX, VARIANT_GROUPED, VARIANT_PER_SLOT, Model, sqclass,
                         exceeds_rho_lower, rtype_str, parse_type, all_types, stage_a_types, type_rank,
                         square_classes, EXCEPTIONAL)
from stageA_verify import FORMAT, CertError, check_cert

INITIAL_G = (-2, -1, Fr(-1, 2), 0, Fr(1, 2), 1, 2)


def _float_row(row, nb):
    return [float(x) for x in row[1]] + [float(row[2].get(bi, 0)) for bi in range(nb)]


def solve_branch(rtype, sq_cls=None, per_slot=False, maxit=80):
    """Returns a CERT dict (see module docstring) for one type or one square-class branch."""
    M = Model(rtype, sq_cls=sq_cls, per_slot=per_slot)
    n, nb = M.n, M.nb
    if n == 0:
        return {"kind": "empty", "n": 0}
    tangents = []                       # (block, g) of every tangent row added, in order
    rows = list(M.rows)                 # static rows, then tangent rows
    rows_f = [_float_row(r, nb) for r in rows]

    def add_tangents(g):
        for bi, gb in enumerate(g):
            row = M.tangent_row(bi, gb)
            tangents.append((bi, Fr(gb)))
            rows.append(row)
            rows_f.append(_float_row(row, nb))

    for g0 in INITIAL_G:
        add_tangents([Fr(g0)] * nb)
    obj = np.array([4 * float(x) for x in M.defi] + [1.0] * nb)
    T_f = [[float(c) for c in M.T[bi]] for bi in range(nb)]
    defi_f = [float(c) for c in M.defi]
    status = None
    for it in range(maxit):
        A = np.array(rows_f)
        b = np.array([float(row[3]) for row in rows])
        res = linprog(obj, A_ub=A, b_ub=b, bounds=[(0, None)] * (n + nb), method="highs")
        if res.status == 2:
            status = "lp-infeasible"
            break
        if res.status != 0:
            status = f"lp-status-{res.status}"
            break
        if res.fun > 70 + 1e-7:
            status = "energy>70"
            break
        x = res.x[:n]
        Tv = [float(np.dot(T_f[bi], x)) for bi in range(nb)]
        q = sum((Tv[bi] - 19 * M.blocks[bi][1]) ** 2 / M.blocks[bi][1] for bi in range(nb)) + 4 * float(np.dot(defi_f, x))
        if q <= 70 + 1e-9:
            # FLOAT verdict only: HiGHS returned a point of the relaxation with energy bound <= 70.
            return {"kind": "none", "reason": f"float LP found a relaxation point with energy bound q={q:.6f} <= 70 (floating-point verdict, not an exact feasibility proof)"}
        add_tangents([Fr((Tv[bi] - 19 * M.blocks[bi][1]) / M.blocks[bi][1]).limit_denominator(2000) for bi in range(nb)])
    else:
        return {"kind": "none", "reason": "tangent iteration limit reached"}
    y = farkas(rows, rows_f, M)
    if y is None:
        return {"kind": "none", "reason": f"float oracle gave no multipliers ({status})"}
    all_rows = rows + [M.energy_row()]
    E = len(all_rows) - 1
    # Make the aggregate coefficient on every epigraph column s_B nonnegative, exactly, by raising the
    # multiplier of the energy row (its x-coefficients are >= 0 and its s-coefficients are all +1).
    for bi in range(nb):
        sc = sum((yv * all_rows[i][2].get(bi, 0) for i, yv in y.items()), Fr(0))
        if sc < 0:
            y[E] = y.get(E, Fr(0)) - sc
    n_static = len(M.rows)

    def row_id(i):
        if i == E:
            return ENERGY_ID
        if i < n_static:
            return M.rows[i][0]
        return f"{TANGENT_PREFIX}{i - n_static}"

    cert = {"kind": "farkas", "n": n,
            "tangents": [[bi, str(g)] for bi, g in tangents],
            "y": {row_id(i): str(v) for i, v in sorted(y.items()) if v != 0}}
    try:
        check_cert(M, cert)             # the verifier's exact test; nothing is written unless it passes
    except CertError as e:
        return {"kind": "none", "reason": f"exact check rejected the oracle's multipliers ({status}): {e}"}
    return cert


def farkas(rows, rows_f, M):
    """Float dual LP proposing multipliers. Returns {row index: Fraction} or None. Untrusted."""
    n, nb = M.n, M.nb
    energy = M.energy_row()
    A = np.array(rows_f + [_float_row(energy, nb)])
    b = np.array([float(row[3]) for row in rows] + [float(energy[3])])
    R = len(b)
    # vars: y (R), l (1). minimize b.y - 73 l
    c = np.concatenate([b, [-73.0]])
    G = np.zeros((n + nb + 1, R + 1))
    G[:n, :R] = -A[:, :n].T
    G[:n, R] = 1.0
    G[n:n + nb, :R] = -A[:, n:].T
    G[n + nb, :R] = -b
    G[n + nb, R] = 73.0
    h = np.zeros(n + nb + 1)
    h[n + nb] = 1.0
    res = linprog(c, A_ub=G, b_ub=h, bounds=[(0, None)] * R + [(None, 0)], method="highs")
    if res.status != 0 or res.fun > -1e-9:
        return None
    y = res.x[:R]
    return {i: Fr(float(y[i])).limit_denominator(10 ** 7) for i in range(R) if y[i] > 1e-12}


def solve_type(rtype, per_slot=False, maxit=80):
    """Returns the certificate record of one root type."""
    rec = {"format": FORMAT, "type": rtype_str(rtype),
           "variant": VARIANT_PER_SLOT if per_slot else VARIANT_GROUPED, "c": 19 - type_rank(rtype)}
    if rec["c"] == 1:
        # Section 3.4.1 (6): branch over rational square classes of positive residuals
        rec["branches"] = [{"sq_cls": cls, "cert": solve_branch(rtype, sq_cls=cls, per_slot=per_slot, maxit=maxit)}
                           for cls in square_classes(rtype)]
    else:
        rec["cert"] = solve_branch(rtype, per_slot=per_slot, maxit=maxit)
    return rec


def record_failures(rec):
    """List of human-readable reasons why this record does not certify its type (empty if it does)."""
    certs = [(f"square class {b['sq_cls']}: ", b["cert"]) for b in rec["branches"]] if "branches" in rec else [("", rec["cert"])]
    return [pre + c.get("reason", "?") for pre, c in certs if c.get("kind") not in ("farkas", "empty")]


def summary_line(rec):
    fails = record_failures(rec)
    if fails:
        return f"{rec['type']}: NOT EXCLUDED ({'; '.join(fails)})"
    if "branches" in rec:
        return f"{rec['type']}: excluded (exact certificates for all {len(rec['branches'])} square-class branches)"
    if rec["cert"]["kind"] == "empty":
        return f"{rec['type']}: excluded (no column survives the filters)"
    return f"{rec['type']}: excluded (exact Farkas certificate on {len(rec['cert']['y'])} rows)"


def open_gz_text(path):
    """Deterministic gzip text writer (no timestamp or file name in the header)."""
    raw = open(path, "wb")
    gz = gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0)
    return io.TextIOWrapper(gz, encoding="utf-8", newline="\n"), gz, raw


def main(argv=None):
    ap = argparse.ArgumentParser(
        description="Generate Stage-A certificates with a float LP oracle; every certificate is checked exactly before it is written.")
    ap.add_argument("--start", type=int, default=0, help="shard index: take types start, start+step, ... (default 0)")
    ap.add_argument("--step", type=int, default=1, help="number of shards (default 1)")
    ap.add_argument("--limit", type=int, default=0, help="only the first K types of the shard (partial run)")
    ap.add_argument("--only", default="", help="comma-separated type names, e.g. A8+A9,A1+A7+A9 (partial run)")
    ap.add_argument("--out-dir", default=None,
                    help="directory for stageA_<start>of<step>.jsonl.gz. Default: certs/ for a full grouped run; "
                         "partial runs (--only/--limit) and --per-slot runs write no file unless --out-dir is given.")
    ap.add_argument("--per-slot", action="store_true",
                    help="Replace the grouped row 'at most one label per A_d factor uses any nonsingleton slot (k>=2)' "
                         "(Lemma 3.7; the row the authors' verifier uses) by the rows the manuscript text literally "
                         "states: one row per slot k>=2. With these rows A8+A9, A1+A7+A9 and A1^3+A5^3 are reported "
                         "NOT EXCLUDED. That verdict is a floating-point LP result (HiGHS returned a point of the "
                         "relaxation with energy bound <= 70), not an exact feasibility proof; 'excluded' verdicts "
                         "remain exact. Try: --per-slot --only A8+A9,A1+A7+A9,A1^3+A5^3")
    ap.add_argument("--quiet", action="store_true", help="do not print one line per type")
    a = ap.parse_args(argv)
    if a.step < 1 or not 0 <= a.start < a.step:
        ap.error("need 0 <= start < step")
    ts = stage_a_types()
    if a.only:
        want = a.only.split(",")
        known = {rtype_str(t) for t in ts}
        unknown = [w for w in want if w not in known]
        if unknown:
            ap.error(f"not a Stage-A type name: {unknown}")
        ts = [t for t in ts if rtype_str(t) in want]
    ts = ts[a.start::a.step]
    if a.limit:
        ts = ts[: a.limit]
    partial = bool(a.only or a.limit)
    out_dir = a.out_dir
    if out_dir is None and not partial and not a.per_slot:
        out_dir = os.path.join(HERE, "certs")
    fh = gz = raw = None
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)
        final = os.path.join(out_dir, f"stageA_{a.start}of{a.step}.jsonl.gz")
        tmp = final + ".tmp"
        fh, gz, raw = open_gz_text(tmp)
    t0 = time.time()
    not_excluded = []
    for t in ts:
        rec = solve_type(t, per_slot=a.per_slot)
        if record_failures(rec):
            not_excluded.append(rec["type"])
        if fh:
            fh.write(json.dumps(rec, separators=(",", ":")) + "\n")
        if not a.quiet and (not fh or record_failures(rec)):
            print(summary_line(rec), flush=True)
    if fh:
        fh.close()
        gz.close()
        raw.close()
        os.replace(tmp, final)          # the shard file appears only when it is complete
    variant = VARIANT_PER_SLOT if a.per_slot else VARIANT_GROUPED
    print(f"# shard {a.start}/{a.step} [{variant} rows]: {len(ts) - len(not_excluded)}/{len(ts)} types excluded with "
          f"exactly verified certificates in {time.time() - t0:.1f}s"
          + (f"; written to {final}" if fh else "; no file written"), file=sys.stderr)
    if not_excluded:
        print(f"# NOT EXCLUDED ({len(not_excluded)}): {', '.join(not_excluded)}"
              + (" [float-LP verdict where the reason says so]" if a.per_slot else ""), file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
