#!/usr/bin/env python3
"""
Verifier 1 (Pure Python 3 stdlib ONLY — zero floats, zero third-party libs)
Independent exact verifier for Row 89c: Ramsey multiplicity constant of K_6 (c_6).

Mathematical definition (from live teorth/optimizationproblems constants/89c.md):
For a symmetric step graphon W on m equal-measure parts with W_{ij} = A_{ij} / D
(integers A_{ij} in {0, ..., D}, A_{ij} = A_{ji}), letting B_{ij} = D - A_{ij}:
    t(K_6, W)     = N_red  / (m^6 * D^15),  N_red  = sum_{v_1..v_6 in [m]} prod_{1<=a<b<=6} A_{v_a, v_b}
    t(K_6, 1 - W) = N_blue / (m^6 * D^15),  N_blue = sum_{v_1..v_6 in [m]} prod_{1<=a<b<=6} B_{v_a, v_b}
    c_6(W)        = (N_red + N_blue) / (m^6 * D^15)
including ALL repeated-vertex tuples (diagonal entries A_{ii}, B_{ii} enter).

Exact multi-prime 61-bit CRT (primes descending from 2^61 - 1) with product
P > 2 * m^6 * D^15, PLUS an independent check prime disjoint from the CRT primes.
"""

import json
import math
import multiprocessing
import operator
import os
import random
import re
import sys
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Strict JSON parser (rejects duplicate keys, floats, booleans, NaN/Inf)
# ---------------------------------------------------------------------------

def _reject_float(s):
    raise ValueError(f"Floating-point literal rejected in certificate JSON: {s!r}")


def _reject_constant(s):
    raise ValueError(f"Non-standard JSON constant rejected: {s!r}")


def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON object key rejected: {k!r}")
        out[k] = v
    return out


def _reject_bools_and_floats_recursive(obj, path="$"):
    if isinstance(obj, bool):
        raise ValueError(f"Boolean value rejected at {path}: {obj!r}")
    if isinstance(obj, float):
        raise ValueError(f"Float value rejected at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _reject_bools_and_floats_recursive(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for idx, v in enumerate(obj):
            _reject_bools_and_floats_recursive(v, f"{path}[{idx}]")


def load_strict_json_str(raw_text):
    data = json.loads(
        raw_text,
        parse_float=_reject_float,
        parse_constant=_reject_constant,
        object_pairs_hook=_reject_dup_keys,
    )
    _reject_bools_and_floats_recursive(data)
    return data


def load_strict_json_file(path):
    with open(path, "r", encoding="utf-8") as f:
        raw_text = f.read()
    return load_strict_json_str(raw_text)


# ---------------------------------------------------------------------------
# Exact decimal string parsing & formatting (zero floats)
# ---------------------------------------------------------------------------

_DECIMAL_RE = re.compile(
    r"^\s*([+-]?)(?:(\d+)(?:\.(\d*))?|\.(\d+))(?:[eE]([+-]?\d+))?\s*$"
)


def parse_exact_decimal(s):
    """Parse an exact decimal string into (num, den) with den >= 1, gcd(num, den) == 1.
    Rejects non-strings, negative bounds, NaN, Inf, and malformed strings.
    """
    if not isinstance(s, str):
        raise ValueError(f"Expected decimal string, got {type(s).__name__}")
    m = _DECIMAL_RE.match(s)
    if not m:
        raise ValueError(f"Invalid exact decimal string: {s!r}")
    sign, int_part, frac_part1, frac_part2, exp_part = m.groups()
    if sign == "-":
        raise ValueError(f"Negative bound string rejected: {s!r}")
    if int_part is None:
        int_part = ""
        frac_part = frac_part2
    else:
        frac_part = frac_part1 if frac_part1 is not None else ""
    digits_str = int_part + frac_part
    digits = int(digits_str)
    exp = int(exp_part) if exp_part is not None else 0
    pow10 = exp - len(frac_part)
    if digits == 0:
        return (0, 1)
    if pow10 >= 0:
        num = digits * (10 ** pow10)
        den = 1
    else:
        num = digits
        den = 10 ** (-pow10)
    g = math.gcd(num, den)
    return (num // g, den // g)


def format_exact_decimal_dp(num, den, dp=30):
    """Return exact truncated and half-up rounded decimal representations to `dp` places.
    Pure integer arithmetic, zero floats.
    """
    scale = 10 ** dp
    # Truncated
    q_trunc = (num * scale) // den
    int_t, frac_t = divmod(q_trunc, scale)
    trunc_str = f"{int_t}.{frac_t:0{dp}d}"
    # Nearest (half-up)
    q_round = (2 * num * scale + den) // (2 * den)
    int_r, frac_r = divmod(q_round, scale)
    round_str = f"{int_r}.{frac_r:0{dp}d}"
    return trunc_str, round_str


# ---------------------------------------------------------------------------
# Deterministic 64-bit primality test & 61-bit CRT primes (descending from 2^61-1)
# ---------------------------------------------------------------------------

# Sinclair (2011) deterministic Miller-Rabin bases for all n < 2^64
_MR_BASES_64 = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def is_prime_u64(n):
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in _MR_BASES_64:
        a_mod = a % n
        if a_mod == 0:
            continue
        x = pow(a_mod, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def select_crt_primes_v1(target_product):
    """Select distinct 61-bit primes descending from 2^61 - 1 so that
    prod(crt_primes) > target_product, plus 1 independent check prime.
    """
    crt_primes = []
    prod = 1
    cand = (1 << 61) - 1  # 2^61 - 1 (Mersenne prime)
    low_bound = 1 << 60
    while prod <= target_product:
        while cand > low_bound and not is_prime_u64(cand):
            cand -= 2
        if cand <= low_bound:
            raise RuntimeError("Exhausted 61-bit prime range")
        crt_primes.append(cand)
        prod *= cand
        cand -= 2
    # Independent check prime (strictly smaller than all CRT primes)
    while cand > low_bound and not is_prime_u64(cand):
        cand -= 2
    if cand <= low_bound:
        raise RuntimeError("Exhausted 61-bit prime range for check prime")
    check_prime = cand
    assert check_prime not in crt_primes
    assert all((1 << 60) < p < (1 << 61) for p in crt_primes)
    assert (1 << 60) < check_prime < (1 << 61)
    assert prod > target_product
    return crt_primes, check_prime


def crt_reconstruct(residues, primes):
    """Exact Chinese Remainder Theorem reconstruction into [0, prod(primes))."""
    assert len(residues) == len(primes) and len(primes) >= 1
    # Garner / iterative two-modulus CRT (exact Python ints)
    x = residues[0] % primes[0]
    mod = primes[0]
    for r, p in zip(residues[1:], primes[1:]):
        r_mod = r % p
        diff = (r_mod - (x % p)) % p
        inv = pow(mod % p, p - 2, p)
        k = (diff * inv) % p
        x += mod * k
        mod *= p
    assert 0 <= x < mod
    for r, p in zip(residues, primes):
        assert x % p == r % p
    return x


# ---------------------------------------------------------------------------
# Certificate schema & block-symmetry validation
# ---------------------------------------------------------------------------

def _require_exact_int(val, name):
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"Field {name!r} must be an exact integer, got {type(val).__name__}")
    return val


def verify_bit_blocks_on_q(q, n, blocks):
    """Explicitly verify:
    (1) blocks is a valid partition of {0, ..., n-1} into non-empty blocks;
    (2) for ALL z in {0, ..., 2^n - 1}, q[z] == q[canonical(z)] under prod_r S_{|B_r|}.
    Returns canonicalized list of sorted blocks.
    """
    if not isinstance(blocks, list):
        raise ValueError("verified_bit_blocks must be a list of lists of integers")
    m = 1 << n
    if n == 0:
        if blocks != []:
            raise ValueError("For m=1 (n=0), verified_bit_blocks must be []")
        return []
    if len(blocks) == 0:
        raise ValueError("verified_bit_blocks cannot be empty when n >= 1")

    seen = set()
    sorted_blocks = []
    for bi, blk in enumerate(blocks):
        if not isinstance(blk, list) or len(blk) == 0:
            raise ValueError(f"verified_bit_blocks[{bi}] must be a non-empty list")
        sblk = []
        for idx in blk:
            b = _require_exact_int(idx, f"verified_bit_blocks[{bi}]")
            if b < 0 or b >= n:
                raise ValueError(f"Bit index {b} out of range [0, {n - 1}]")
            if b in seen:
                raise ValueError(f"Duplicate bit index {b} in verified_bit_blocks")
            seen.add(b)
            sblk.append(b)
        sblk.sort()
        sorted_blocks.append(sblk)

    if len(seen) != n:
        missing = sorted(set(range(n)) - seen)
        raise ValueError(f"verified_bit_blocks does not cover all bits; missing {missing}")

    # Precompute block bitmasks and canonical weight->bitmask tables
    block_masks = []
    block_canon_masks = []
    for sblk in sorted_blocks:
        bmask = 0
        for b in sblk:
            bmask |= (1 << b)
        block_masks.append(bmask)
        cmasks = [0]
        cur = 0
        for b in sblk:
            cur |= (1 << b)
            cmasks.append(cur)
        block_canon_masks.append(cmasks)

    # Check ALL z in {0, ..., m-1}: q[z] == q[canonical(z)]
    for z in range(m):
        cz = 0
        for bmask, cmasks in zip(block_masks, block_canon_masks):
            w = bin(z & bmask).count("1")
            cz |= cmasks[w]
        if q[z] != q[cz]:
            raise ValueError(
                f"Block-symmetry violation at z={z} (canonical z={cz}): "
                f"q[{z}]={q[z]} != q[{cz}]={q[cz]}"
            )

    return sorted_blocks


def validate_certificate(cert):
    if not isinstance(cert, dict):
        raise ValueError("Certificate root must be a JSON object")

    if cert.get("type") != "ramsey_k6_graphon":
        raise ValueError(f"Invalid certificate type: {cert.get('type')!r}")

    label = cert.get("label")
    if not isinstance(label, str) or not label.strip():
        raise ValueError("Certificate 'label' must be a non-empty string")

    rep = cert.get("representation")
    if rep not in ("cayley_xor", "symmetric_matrix"):
        raise ValueError(f"Invalid representation: {rep!r}")

    if "m" not in cert or "denom" not in cert:
        raise ValueError("Certificate must include 'm' and 'denom'")
    m = _require_exact_int(cert["m"], "m")
    denom = _require_exact_int(cert["denom"], "denom")
    if m < 1:
        raise ValueError(f"'m' must be >= 1, got {m}")
    if denom < 1:
        raise ValueError(f"'denom' must be >= 1, got {denom}")

    rel = cert.get("claimed_relation")
    if rel not in ("<", "<="):
        raise ValueError(f"'claimed_relation' must be '<' or '<=', got {rel!r}")

    if "claimed_factor_2m14_str" not in cert or "claimed_upper_bound_str" not in cert:
        raise ValueError("Certificate must include 'claimed_factor_2m14_str' and 'claimed_upper_bound_str'")
    b1_num, b1_den = parse_exact_decimal(cert["claimed_factor_2m14_str"])
    b2_num, b2_den = parse_exact_decimal(cert["claimed_upper_bound_str"])

    parsed = {
        "label": label,
        "representation": rep,
        "m": m,
        "denom": denom,
        "claimed_relation": rel,
        "claimed_factor_2m14_str": cert["claimed_factor_2m14_str"],
        "claimed_upper_bound_str": cert["claimed_upper_bound_str"],
        "b1": (b1_num, b1_den),
        "b2": (b2_num, b2_den),
    }

    if rep == "cayley_xor":
        if "W" in cert and cert["W"] is not None:
            raise ValueError("'W' must not be present for cayley_xor representation")
        if "q" not in cert or not isinstance(cert["q"], list):
            raise ValueError("'q' must be a list of length m for cayley_xor representation")
        if (m & (m - 1)) != 0:
            raise ValueError(f"For cayley_xor, m must be a power of 2, got {m}")
        n = m.bit_length() - 1
        if "n" in cert and cert["n"] is not None:
            n_field = _require_exact_int(cert["n"], "n")
            if n_field != n:
                raise ValueError(f"Metadata mismatch: n={n_field} does not match m={m} (2^{n})")
        q = cert["q"]
        if len(q) != m:
            raise ValueError(f"Metadata mismatch: len(q)={len(q)} != m={m}")
        q_clean = []
        for idx, val in enumerate(q):
            iv = _require_exact_int(val, f"q[{idx}]")
            if iv < 0 or iv > denom:
                raise ValueError(f"Entry q[{idx}]={iv} out of valid range [0, {denom}]")
            q_clean.append(iv)
        blocks = cert.get("verified_bit_blocks", None)
        if blocks is not None:
            sorted_blocks = verify_bit_blocks_on_q(q_clean, n, blocks)
        else:
            sorted_blocks = None
        parsed["n"] = n
        parsed["q"] = q_clean
        parsed["verified_bit_blocks"] = sorted_blocks
    else:
        if "q" in cert and cert["q"] is not None:
            raise ValueError("'q' must not be present for symmetric_matrix representation")
        if "verified_bit_blocks" in cert and cert["verified_bit_blocks"] is not None:
            raise ValueError("'verified_bit_blocks' is only valid for cayley_xor representation")
        if "W" not in cert or not isinstance(cert["W"], list):
            raise ValueError("'W' must be an m x m matrix for symmetric_matrix representation")
        W = cert["W"]
        if len(W) != m:
            raise ValueError(f"Metadata mismatch: len(W)={len(W)} != m={m}")
        W_clean = []
        for i, row in enumerate(W):
            if not isinstance(row, list) or len(row) != m:
                raise ValueError(f"Metadata mismatch: len(W[{i}]) != m={m}")
            row_clean = []
            for j, val in enumerate(row):
                iv = _require_exact_int(val, f"W[{i}][{j}]")
                if iv < 0 or iv > denom:
                    raise ValueError(f"Entry W[{i}][{j}]={iv} out of valid range [0, {denom}]")
                row_clean.append(iv)
            W_clean.append(row_clean)
        for i in range(m):
            for j in range(i + 1, m):
                if W_clean[i][j] != W_clean[j][i]:
                    raise ValueError(
                        f"Asymmetric matrix W: W[{i}][{j}]={W_clean[i][j]} != W[{j}][{i}]={W_clean[j][i]}"
                    )
        parsed["W"] = W_clean

    return parsed


# ---------------------------------------------------------------------------
# Exact orbit enumeration for verified_bit_blocks (G x S_3 on pairs (x, y))
# ---------------------------------------------------------------------------

def _fact_table(n):
    f = [1] * (n + 1)
    for i in range(1, n + 1):
        f[i] = f[i - 1] * i
    return f


def _block_4tuples(k, fact):
    """All (c00, c01, c10, c11) summing to k, with exact multinomial weight."""
    fk = fact[k]
    res = []
    for c00 in range(k + 1):
        r1 = k - c00
        f0 = fact[c00]
        for c01 in range(r1 + 1):
            r2 = r1 - c01
            f01 = f0 * fact[c01]
            for c10 in range(r2 + 1):
                c11 = r2 - c10
                w = fk // (f01 * fact[c10] * fact[c11])
                res.append(((c00, c01, c10, c11), w))
    return res


def _canonical_s3_key(counts_tuple):
    """Canonical key under simultaneous S_3 action on (c01, c10, c11) across all blocks."""
    # The 6 permutations of indices (1, 2, 3) leaving index 0 (c00) fixed
    k0 = counts_tuple
    k1 = tuple((c[0], c[2], c[1], c[3]) for c in counts_tuple)
    k2 = tuple((c[0], c[1], c[3], c[2]) for c in counts_tuple)
    k3 = tuple((c[0], c[3], c[1], c[2]) for c in counts_tuple)
    k4 = tuple((c[0], c[3], c[2], c[1]) for c in counts_tuple)
    k5 = tuple((c[0], c[2], c[3], c[1]) for c in counts_tuple)
    return min(k0, k1, k2, k3, k4, k5)


def enumerate_gs3_orbits(sorted_blocks, m):
    """Enumerate all (G x S_3)-orbits of pairs (x, y) in (F_2^n)^2.
    Returns list of (counts_tuple, x_rep, y_rep, exact_weight).
    Asserts sum(exact_weight) == m^2.
    """
    if len(sorted_blocks) == 0:
        assert m == 1
        return [((), 0, 0, 1)]

    max_k = max(len(b) for b in sorted_blocks)
    fact = _fact_table(max_k)
    per_block = [_block_4tuples(len(b), fact) for b in sorted_blocks]

    # Cartesian product across blocks, aggregating by S_3 canonical key
    orbit_map = {}

    def dfs(r, cur_counts, cur_w):
        if r == len(per_block):
            key = _canonical_s3_key(tuple(cur_counts))
            orbit_map[key] = orbit_map.get(key, 0) + cur_w
            return
        for tup, w in per_block[r]:
            cur_counts.append(tup)
            dfs(r + 1, cur_counts, cur_w * w)
            cur_counts.pop()

    dfs(0, [], 1)

    total_w = sum(orbit_map.values())
    if total_w != m * m:
        raise RuntimeError(f"Orbit weight sanity check failed: {total_w} != {m * m}")

    orbits = []
    for key in sorted(orbit_map.keys()):
        w_xy = orbit_map[key]
        x_rep = 0
        y_rep = 0
        for sblk, (c00, c01, c10, c11) in zip(sorted_blocks, key):
            pos = c00
            for _ in range(c01):
                y_rep |= (1 << sblk[pos])
                pos += 1
            for _ in range(c10):
                x_rep |= (1 << sblk[pos])
                pos += 1
            for _ in range(c11):
                x_rep |= (1 << sblk[pos])
                y_rep |= (1 << sblk[pos])
                pos += 1
            assert pos == len(sblk)
        orbits.append((key, x_rep, y_rep, w_xy))
    return orbits


def enumerate_h_orbits_on_support(sorted_blocks, counts_tuple, m, pos_in_s, s_len):
    """For fixed (x, y) representative described by counts_tuple, enumerate all H-orbits
    of u in F_2^n (where H = Stab_G(x, y)) and return those inside support S as
    [(u_idx_in_S, exact_orbit_size), ...].
    Explicitly asserts total H-orbit sum == m AND filtered sum == len(S).
    """
    if len(sorted_blocks) == 0:
        assert m == 1
        if 0 in pos_in_s:
            return [(pos_in_s[0], 1)]
        return []

    # Build non-empty sub-blocks P_1, ..., P_L
    sub_prefix_masks = []
    sub_comb_weights = []
    for sblk, (c00, c01, c10, c11) in zip(sorted_blocks, counts_tuple):
        offset = 0
        for c_len in (c00, c01, c10, c11):
            if c_len > 0:
                p_masks = [0]
                cur = 0
                for t in range(c_len):
                    cur |= (1 << sblk[offset + t])
                    p_masks.append(cur)
                c_weights = [math.comb(c_len, a) for a in range(c_len + 1)]
                sub_prefix_masks.append(p_masks)
                sub_comb_weights.append(c_weights)
                offset += c_len
        assert offset == len(sblk)

    u_reps = []
    total_all = 0
    total_in_s = 0
    L = len(sub_prefix_masks)

    def dfs(idx, u_val, w_val):
        nonlocal total_all, total_in_s
        if idx == L:
            total_all += w_val
            si = pos_in_s.get(u_val, -1)
            if si >= 0:
                total_in_s += w_val
                u_reps.append((si, w_val))
            return
        pm = sub_prefix_masks[idx]
        cw = sub_comb_weights[idx]
        for a in range(len(pm)):
            dfs(idx + 1, u_val | pm[a], w_val * cw[a])

    dfs(0, 0, 1)
    if total_all != m:
        raise RuntimeError(f"H-orbit total size mismatch: {total_all} != {m}")
    if total_in_s != s_len:
        raise RuntimeError(f"H-orbit support size mismatch: {total_in_s} != {s_len}")
    return u_reps


# ---------------------------------------------------------------------------
# Exact trace evaluation mod each prime p
# ---------------------------------------------------------------------------

def _trace_u_le_v_le_w_mod_p(d_p, subA_diag_p, subA_upper_p, p):
    """Exact tr((D A)^3) mod p using ordered u <= v <= w on support S.
    subA_upper_p[ui] = [A[S[ui], S[wi]] mod p for wi in range(ui + 1, s)].
    """
    s = len(d_p)
    mul = operator.mul
    tr = 0
    for ui in range(s):
        du = d_p[ui]
        if du == 0:
            continue
        auu = subA_diag_p[ui]
        # u == v == w (mult 1)
        du2 = (du * du) % p
        if auu != 0:
            auu2 = (auu * auu) % p
            tr += (du2 * du % p) * (auu2 * auu % p) % p

        row_u = subA_upper_p[ui]  # length s - 1 - ui, indexed by offset k = wi - ui - 1
        rem = s - 1 - ui
        if rem == 0:
            continue

        # Build e_u[k] = d_p[ui + 1 + k] * row_u[k] % p
        d_tail = d_p[ui + 1 :]
        e_u = [(d_tail[k] * row_u[k]) % p for k in range(rem)]

        # u == v < w (mult 3): 3 * du^2 * auu * sum_{k} e_u[k] * row_u[k]
        if auu != 0:
            s_uv_w = sum(map(mul, e_u, row_u)) % p
            tr += 3 * ((du2 * auu) % p) * s_uv_w % p

        # u < v == w (mult 3): 3 * du * sum_{k} d_tail[k] * e_u[k] * row_u[k] * A[v,v]
        # and u < v < w (mult 6): 6 * du * sum_{k} e_u[k] * sum_{l > k} e_u[l] * A[v, w]
        acc_v_eq_w = 0
        acc_v_lt_w = 0
        for k in range(rem):
            ek = e_u[k]
            if ek == 0:
                continue
            vi = ui + 1 + k
            avv = subA_diag_p[vi]
            if avv != 0:
                acc_v_eq_w += (d_tail[k] * ek % p) * (row_u[k] * avv % p) % p
            if k + 1 < rem:
                dot = sum(map(mul, e_u[k + 1 :], subA_upper_p[vi])) % p
                acc_v_lt_w += (ek * dot) % p
        tr += 3 * (du * (acc_v_eq_w % p) % p)
        tr += 6 * (du * (acc_v_lt_w % p) % p)
    return tr % p


def _eval_cayley_orbit_chunk(args):
    """Worker for a chunk of (G x S_3) orbits across ALL primes (CRT + check)."""
    q_red, q_blue, sorted_blocks, m, denom, primes, orbits_chunk = args
    num_p = len(primes)
    min_p = min(primes)
    small_denom = denom < min_p
    mul = operator.mul

    red_sums = [0] * num_p
    blue_sums = [0] * num_p

    for counts_tuple, x, y, w_xy in orbits_chunk:
        for color_idx, q_arr in ((0, q_red), (1, q_blue)):
            qx = q_arr[x]
            qy = q_arr[y]
            qxy = q_arr[x ^ y]
            if qx == 0 or qy == 0 or qxy == 0:
                continue

            # Support S = {u : q[u]*q[x^u]*q[y^u] != 0}
            S = [u for u in range(m) if q_arr[u] and q_arr[x ^ u] and q_arr[y ^ u]]
            s = len(S)
            if s == 0:
                continue

            pos_in_s = {u: idx for idx, u in enumerate(S)}
            u_reps = enumerate_h_orbits_on_support(sorted_blocks, counts_tuple, m, pos_in_s, s)
            use_h_compress = (len(u_reps) * 3 < s)

            # Build upper triangular submatrix of raw q_arr once per orbit (if small_denom)
            if small_denom:
                subA_upper_raw = [
                    [q_arr[S[vi] ^ S[wi]] for wi in range(vi + 1, s)]
                    for vi in range(s)
                ]
                if use_h_compress:
                    u_rows_raw = [
                        (u_idx, w_u, [q_arr[S[u_idx] ^ S[vi]] for vi in range(s)])
                        for (u_idx, w_u) in u_reps
                    ]

            sums_target = red_sums if color_idx == 0 else blue_sums

            for pi, p in enumerate(primes):
                tri_p = ((qx % p) * (qy % p) % p) * (qxy % p) % p
                if tri_p == 0:
                    continue
                if small_denom:
                    d_p = [
                        ((q_arr[u] * q_arr[x ^ u]) % p) * q_arr[y ^ u] % p
                        for u in S
                    ]
                    subA_upper_p = subA_upper_raw
                    q0_p = q_arr[0]
                else:
                    d_p = [
                        (((q_arr[u] % p) * (q_arr[x ^ u] % p)) % p) * (q_arr[y ^ u] % p) % p
                        for u in S
                    ]
                    subA_upper_p = [
                        [q_arr[S[vi] ^ S[wi]] % p for wi in range(vi + 1, s)]
                        for vi in range(s)
                    ]
                    q0_p = q_arr[0] % p

                if use_h_compress:
                    tr_p = 0
                    if small_denom:
                        for u_idx, w_u, u_row in u_rows_raw:
                            du = d_p[u_idx]
                            if du == 0:
                                continue
                            e = [(d_p[vi] * u_row[vi]) % p for vi in range(s)]
                            diag = (sum(map(mul, e, e)) % p) * q0_p % p
                            off = 0
                            for vi in range(s - 1):
                                ev = e[vi]
                                if ev:
                                    off += ev * (sum(map(mul, e[vi + 1 :], subA_upper_p[vi])) % p)
                            tu = (diag + 2 * (off % p)) % p
                            tr_p = (tr_p + ((w_u % p) * du % p) * tu) % p
                    else:
                        for u_idx, w_u in u_reps:
                            du = d_p[u_idx]
                            if du == 0:
                                continue
                            u_val = S[u_idx]
                            e = [(d_p[vi] * (q_arr[u_val ^ S[vi]] % p)) % p for vi in range(s)]
                            diag = (sum(map(mul, e, e)) % p) * q0_p % p
                            off = 0
                            for vi in range(s - 1):
                                ev = e[vi]
                                if ev:
                                    off += ev * (sum(map(mul, e[vi + 1 :], subA_upper_p[vi])) % p)
                            tu = (diag + 2 * (off % p)) % p
                            tr_p = (tr_p + ((w_u % p) * du % p) * tu) % p
                else:
                    subA_diag_p = [q0_p] * s
                    tr_p = _trace_u_le_v_le_w_mod_p(d_p, subA_diag_p, subA_upper_p, p)

                contrib = ((m % p) * (w_xy % p) % p) * (tri_p * tr_p % p) % p
                sums_target[pi] = (sums_target[pi] + contrib) % p

    return red_sums, blue_sums


def _eval_cayley_direct_chunk(args):
    """Direct root-fixed Cayley XOR evaluation (no verified_bit_blocks)."""
    q_red, q_blue, m, denom, primes, pairs_chunk = args
    num_p = len(primes)
    min_p = min(primes)
    small_denom = denom < min_p

    red_sums = [0] * num_p
    blue_sums = [0] * num_p

    for x, y, w_xy in pairs_chunk:
        for color_idx, q_arr in ((0, q_red), (1, q_blue)):
            qx = q_arr[x]
            qy = q_arr[y]
            qxy = q_arr[x ^ y]
            if qx == 0 or qy == 0 or qxy == 0:
                continue
            S = [u for u in range(m) if q_arr[u] and q_arr[x ^ u] and q_arr[y ^ u]]
            s = len(S)
            if s == 0:
                continue
            if small_denom:
                subA_upper_raw = [
                    [q_arr[S[vi] ^ S[wi]] for wi in range(vi + 1, s)]
                    for vi in range(s)
                ]
            sums_target = red_sums if color_idx == 0 else blue_sums
            for pi, p in enumerate(primes):
                tri_p = ((qx % p) * (qy % p) % p) * (qxy % p) % p
                if tri_p == 0:
                    continue
                if small_denom:
                    d_p = [((q_arr[u] * q_arr[x ^ u]) % p) * q_arr[y ^ u] % p for u in S]
                    subA_upper_p = subA_upper_raw
                    q0_p = q_arr[0]
                else:
                    d_p = [
                        (((q_arr[u] % p) * (q_arr[x ^ u] % p)) % p) * (q_arr[y ^ u] % p) % p
                        for u in S
                    ]
                    subA_upper_p = [
                        [q_arr[S[vi] ^ S[wi]] % p for wi in range(vi + 1, s)]
                        for vi in range(s)
                    ]
                    q0_p = q_arr[0] % p
                subA_diag_p = [q0_p] * s
                tr_p = _trace_u_le_v_le_w_mod_p(d_p, subA_diag_p, subA_upper_p, p)
                contrib = ((m % p) * (w_xy % p) % p) * (tri_p * tr_p % p) % p
                sums_target[pi] = (sums_target[pi] + contrib) % p

    return red_sums, blue_sums


def _eval_symmat_chunk(args):
    """Exact symmetric_matrix evaluation over a chunk of i indices."""
    W_red, W_blue, m, denom, primes, i_list = args
    num_p = len(primes)
    min_p = min(primes)
    small_denom = denom < min_p

    red_sums = [0] * num_p
    blue_sums = [0] * num_p

    for color_idx, A in ((0, W_red), (1, W_blue)):
        sums_target = red_sums if color_idx == 0 else blue_sums
        for i in i_list:
            row_i = A[i]
            for j in range(i, m):
                aij = row_i[j]
                if aij == 0:
                    continue
                row_j = A[j]
                for k in range(j, m):
                    aik = row_i[k]
                    ajk = row_j[k]
                    if aik == 0 or ajk == 0:
                        continue
                    row_k = A[k]
                    if i == j == k:
                        mult = 1
                    elif i == j or j == k:
                        mult = 3
                    else:
                        mult = 6
                    S = [u for u in range(m) if row_i[u] and row_j[u] and row_k[u]]
                    s = len(S)
                    if s == 0:
                        continue
                    if small_denom:
                        subA_diag_raw = [A[u][u] for u in S]
                        subA_upper_raw = [
                            [A[S[vi]][S[wi]] for wi in range(vi + 1, s)]
                            for vi in range(s)
                        ]
                    for pi, p in enumerate(primes):
                        tri_p = ((aij % p) * (aik % p) % p) * (ajk % p) % p
                        if tri_p == 0:
                            continue
                        if small_denom:
                            d_p = [((row_i[u] * row_j[u]) % p) * row_k[u] % p for u in S]
                            subA_diag_p = subA_diag_raw
                            subA_upper_p = subA_upper_raw
                        else:
                            d_p = [
                                (((row_i[u] % p) * (row_j[u] % p)) % p) * (row_k[u] % p) % p
                                for u in S
                            ]
                            subA_diag_p = [A[u][u] % p for u in S]
                            subA_upper_p = [
                                [A[S[vi]][S[wi]] % p for wi in range(vi + 1, s)]
                                for vi in range(s)
                            ]
                        tr_p = _trace_u_le_v_le_w_mod_p(d_p, subA_diag_p, subA_upper_p, p)
                        contrib = (mult * tri_p % p) * tr_p % p
                        sums_target[pi] = (sums_target[pi] + contrib) % p

    return red_sums, blue_sums


def compute_exact_counts_crt(parsed, max_workers=None):
    """Compute exact (N_red, N_blue, crt_primes, check_prime) via multi-prime 61-bit CRT."""
    m = parsed["m"]
    denom = parsed["denom"]
    M_denom = (m ** 6) * (denom ** 15)
    target_product = 2 * M_denom
    crt_primes, check_prime = select_crt_primes_v1(target_product)
    all_primes = crt_primes + [check_prime]
    num_p = len(all_primes)

    if max_workers is None:
        max_workers = os.cpu_count() or 1
    if max_workers < 1:
        max_workers = 1

    rep = parsed["representation"]
    if rep == "cayley_xor":
        q_red = parsed["q"]
        q_blue = [denom - v for v in q_red]
        blocks = parsed["verified_bit_blocks"]
        if blocks is not None:
            orbits = enumerate_gs3_orbits(blocks, m)
            use_pool = (max_workers > 1 and m >= 32 and len(orbits) >= 8)
            if use_pool:
                n_chunks = min(len(orbits), max_workers * 4)
                chunks = [orbits[i::n_chunks] for i in range(n_chunks)]
                tasks = [
                    (q_red, q_blue, blocks, m, denom, all_primes, ch)
                    for ch in chunks if ch
                ]
                with multiprocessing.Pool(processes=min(max_workers, len(tasks))) as pool:
                    results = pool.map(_eval_cayley_orbit_chunk, tasks)
            else:
                results = [_eval_cayley_orbit_chunk((q_red, q_blue, blocks, m, denom, all_primes, orbits))]
        else:
            # Direct root-fixed mode using exact S_3 symmetry of (0, x, y)
            pair_map = {}
            for x in range(m):
                for y in range(m):
                    xy = x ^ y
                    key = min((x, y), (y, x), (x, xy), (xy, x), (y, xy), (xy, y))
                    pair_map[key] = pair_map.get(key, 0) + 1
            if sum(pair_map.values()) != m * m:
                raise RuntimeError("Direct Cayley pair weight mismatch")
            pairs = [(x, y, w) for (x, y), w in sorted(pair_map.items())]
            use_pool = (max_workers > 1 and m >= 32 and len(pairs) >= 16)
            if use_pool:
                n_chunks = min(len(pairs), max_workers * 4)
                chunks = [pairs[i::n_chunks] for i in range(n_chunks)]
                tasks = [
                    (q_red, q_blue, m, denom, all_primes, ch)
                    for ch in chunks if ch
                ]
                with multiprocessing.Pool(processes=min(max_workers, len(tasks))) as pool:
                    results = pool.map(_eval_cayley_direct_chunk, tasks)
            else:
                results = [_eval_cayley_direct_chunk((q_red, q_blue, m, denom, all_primes, pairs))]
    else:
        W_red = parsed["W"]
        W_blue = [[denom - v for v in row] for row in W_red]
        # Sanity check triple multiplicities count
        total_triples = 0
        for i in range(m):
            for j in range(i, m):
                for k in range(j, m):
                    total_triples += 1 if i == j == k else (3 if (i == j or j == k) else 6)
        if total_triples != m ** 3:
            raise RuntimeError("Symmetric matrix triple count mismatch")

        i_indices = list(range(m))
        use_pool = (max_workers > 1 and m >= 16)
        if use_pool:
            n_chunks = min(m, max_workers * 2)
            chunks = [i_indices[c::n_chunks] for c in range(n_chunks)]
            tasks = [
                (W_red, W_blue, m, denom, all_primes, ch)
                for ch in chunks if ch
            ]
            with multiprocessing.Pool(processes=min(max_workers, len(tasks))) as pool:
                results = pool.map(_eval_symmat_chunk, tasks)
        else:
            results = [_eval_symmat_chunk((W_red, W_blue, m, denom, all_primes, i_indices))]

    red_res = [0] * num_p
    blue_res = [0] * num_p
    for r_part, b_part in results:
        for pi, p in enumerate(all_primes):
            red_res[pi] = (red_res[pi] + r_part[pi]) % p
            blue_res[pi] = (blue_res[pi] + b_part[pi]) % p

    N_red = crt_reconstruct(red_res[:-1], crt_primes)
    N_blue = crt_reconstruct(blue_res[:-1], crt_primes)

    # Independent check-prime verification
    if N_red % check_prime != red_res[-1]:
        raise RuntimeError(
            f"CRT check-prime MISMATCH for N_red: {N_red % check_prime} != {red_res[-1]}"
        )
    if N_blue % check_prime != blue_res[-1]:
        raise RuntimeError(
            f"CRT check-prime MISMATCH for N_blue: {N_blue % check_prime} != {blue_res[-1]}"
        )
    if N_red < 0 or N_red > M_denom or N_blue < 0 or N_blue > M_denom or (N_red + N_blue) > M_denom:
        raise RuntimeError("Reconstructed counts outside valid [0, m^6 * D^15] bounds")

    return N_red, N_blue, M_denom, crt_primes, check_prime


# ---------------------------------------------------------------------------
# Full certificate verification pipeline
# ---------------------------------------------------------------------------

def verify_certificate_dict(cert, max_workers=None):
    t0_ns = time.monotonic_ns()
    parsed = validate_certificate(cert)
    N_red, N_blue, M_denom, crt_primes, check_prime = compute_exact_counts_crt(
        parsed, max_workers=max_workers
    )
    N_total = N_red + N_blue
    g = math.gcd(N_total, M_denom)
    red_num = N_total // g
    red_den = M_denom // g

    c6_trunc, c6_round = format_exact_decimal_dp(N_total, M_denom, 30)
    f14_trunc, f14_round = format_exact_decimal_dp(N_total * 16384, M_denom, 30)

    rel = parsed["claimed_relation"]
    b1_num, b1_den = parsed["b1"]
    b2_num, b2_den = parsed["b2"]

    # Exact cross-multiplied inequalities:
    # 1) c_6(W) rel B1 * 2^-14  <=>  N_total * b1_den * 16384  rel  b1_num * M_denom
    lhs1 = N_total * b1_den * 16384
    rhs1 = b1_num * M_denom
    pass1 = (lhs1 < rhs1) if rel == "<" else (lhs1 <= rhs1)

    # 2) c_6(W) rel B2  <=>  N_total * b2_den  rel  b2_num * M_denom
    lhs2 = N_total * b2_den
    rhs2 = b2_num * M_denom
    pass2 = (lhs2 < rhs2) if rel == "<" else (lhs2 <= rhs2)

    elapsed_ns = time.monotonic_ns() - t0_ns
    elapsed_ms = elapsed_ns // 1_000_000

    return {
        "status": "PASS" if (pass1 and pass2) else "FAIL",
        "verifier": "V1_python_stdlib",
        "label": parsed["label"],
        "representation": parsed["representation"],
        "m": parsed["m"],
        "denom": parsed["denom"],
        "verified_bit_blocks": parsed.get("verified_bit_blocks"),
        "N_red": str(N_red),
        "N_blue": str(N_blue),
        "N_total": str(N_total),
        "M_denom": str(M_denom),
        "reduced_num": str(red_num),
        "reduced_den": str(red_den),
        "c6_30dp_trunc": c6_trunc,
        "c6_30dp_round": c6_round,
        "c6_x2p14_30dp_trunc": f14_trunc,
        "c6_x2p14_30dp_round": f14_round,
        "crt_prime_count": len(crt_primes),
        "crt_primes": [str(p) for p in crt_primes],
        "check_prime": str(check_prime),
        "check_prime_ok": True,
        "claimed_relation": rel,
        "claimed_factor_2m14_str": parsed["claimed_factor_2m14_str"],
        "ineq_factor_2m14": "PASS" if pass1 else "FAIL",
        "claimed_upper_bound_str": parsed["claimed_upper_bound_str"],
        "ineq_upper_bound": "PASS" if pass2 else "FAIL",
        "elapsed_ms": elapsed_ms,
    }


def verify_file(path, max_workers=None):
    cert = load_strict_json_file(path)
    return verify_certificate_dict(cert, max_workers=max_workers)


# ---------------------------------------------------------------------------
# Literal O(m^6) Fraction brute-force oracle for --self-test
# ---------------------------------------------------------------------------

def brute_force_fraction_oracle(A, denom):
    """Literal O(m^6) Fraction oracle directly from the mathematical definition:
    c_6(W) = (1/m^6) sum_{v1..v6 in [m]} (prod_{a<b} W_{v_a, v_b} + prod_{a<b} (1 - W_{v_a, v_b}))
    Zero algebraic shortcuts; includes ALL repeated-vertex tuples and diagonals.
    """
    m = len(A)
    W = [[Fraction(A[i][j], denom) for j in range(m)] for i in range(m)]
    Wb = [[Fraction(denom - A[i][j], denom) for j in range(m)] for i in range(m)]
    red_sum = Fraction(0)
    blue_sum = Fraction(0)
    rng = range(m)
    for v1 in rng:
        W1 = W[v1]
        B1 = Wb[v1]
        for v2 in rng:
            r12 = W1[v2]
            b12 = B1[v2]
            W2 = W[v2]
            B2 = Wb[v2]
            for v3 in rng:
                r123 = r12 * W1[v3] * W2[v3]
                b123 = b12 * B1[v3] * B2[v3]
                W3 = W[v3]
                B3 = Wb[v3]
                for v4 in rng:
                    r4 = r123 * W1[v4] * W2[v4] * W3[v4]
                    b4 = b123 * B1[v4] * B2[v4] * B3[v4]
                    if r4 == 0 and b4 == 0:
                        continue
                    W4 = W[v4]
                    B4 = Wb[v4]
                    for v5 in rng:
                        r5 = r4 * W1[v5] * W2[v5] * W3[v5] * W4[v5]
                        b5 = b4 * B1[v5] * B2[v5] * B3[v5] * B4[v5]
                        if r5 == 0 and b5 == 0:
                            continue
                        W5 = W[v5]
                        B5 = Wb[v5]
                        for v6 in rng:
                            if r5 != 0:
                                red_sum += r5 * W1[v6] * W2[v6] * W3[v6] * W4[v6] * W5[v6]
                            if b5 != 0:
                                blue_sum += b5 * B1[v6] * B2[v6] * B3[v6] * B4[v6] * B5[v6]
    m6 = Fraction(m ** 6)
    return red_sum / m6, blue_sum / m6


def _build_block_symmetric_q(n, blocks, denom, rng):
    m = 1 << n
    sorted_blocks = [sorted(b) for b in blocks]
    block_masks = []
    for sblk in sorted_blocks:
        bm = 0
        for b in sblk:
            bm |= (1 << b)
        block_masks.append(bm)
    weight_vals = {}
    q = []
    for z in range(m):
        w_tup = tuple(bin(z & bm).count("1") for bm in block_masks)
        if w_tup not in weight_vals:
            # Bias to include 0, denom, and interior values (including nonzero q[0])
            pick = rng.randrange(5)
            if pick == 0:
                weight_vals[w_tup] = 0
            elif pick == 1:
                weight_vals[w_tup] = denom
            else:
                weight_vals[w_tup] = rng.randint(1, max(1, denom - 1))
        q.append(weight_vals[w_tup])
    # Ensure nonzero diagonal at least sometimes
    if q[0] == 0:
        q[0] = rng.randint(1, denom)
    return q


def run_self_test():
    print("=== Verifier 1 (Python stdlib) --self-test ===")
    rng = random.Random(20261126)

    # 1. Strict JSON rejection checks (dup keys, bools, floats)
    bad_jsons = [
        ('{"a": 1, "a": 2}', "duplicate key"),
        ('{"a": true}', "boolean true"),
        ('{"a": false}', "boolean false"),
        ('{"a": 1.5}', "float literal"),
        ('{"a": 1e-5}', "sci float literal"),
        ('{"a": [1, 2, false]}', "nested boolean"),
        ('{"a": NaN}', "NaN constant"),
    ]
    for raw, desc in bad_jsons:
        try:
            load_strict_json_str(raw)
            raise AssertionError(f"Strict JSON parser FAILED to reject {desc}: {raw}")
        except ValueError:
            pass
    print("[PASS] Strict JSON parser rejects duplicate keys, booleans, floats, NaN")

    # 2. Random symmetric_matrix tests against literal O(m^6) Fraction oracle (m=2,3,4,5,6)
    for m in (2, 3, 4, 5, 6):
        denom = rng.choice([7, 13, 100, 1000003])
        W = [[0] * m for _ in range(m)]
        for i in range(m):
            for j in range(i, m):
                v = rng.randint(0, denom)
                W[i][j] = v
                W[j][i] = v
        # Force nonzero diagonal
        W[0][0] = rng.randint(1, denom)
        W[m - 1][m - 1] = rng.randint(1, denom)

        t_red, t_blue = brute_force_fraction_oracle(W, denom)
        t_tot = t_red + t_blue
        cert = {
            "type": "ramsey_k6_graphon",
            "label": f"selftest_sym_m{m}",
            "representation": "symmetric_matrix",
            "m": m,
            "denom": denom,
            "W": W,
            "claimed_factor_2m14_str": "16384",
            "claimed_upper_bound_str": "1",
            "claimed_relation": "<=",
        }
        res = verify_certificate_dict(cert, max_workers=1)
        got_red = Fraction(int(res["N_red"]), int(res["M_denom"]))
        got_blue = Fraction(int(res["N_blue"]), int(res["M_denom"]))
        assert got_red == t_red, f"sym m={m} red mismatch: {got_red} != {t_red}"
        assert got_blue == t_blue, f"sym m={m} blue mismatch: {got_blue} != {t_blue}"
        assert Fraction(int(res["reduced_num"]), int(res["reduced_den"])) == t_tot
        assert res["status"] == "PASS"
    print("[PASS] Random symmetric_matrix m in {2,3,4,5,6} (nonzero diagonals) match O(m^6) Fraction oracle")

    # 3. Random cayley_xor (direct root-fixed AND verified_bit_blocks) on n=1,2,3 (m=2,4,8)
    #    against literal O(m^6) Fraction oracle!
    for n, block_configs in (
        (1, [None, [[0]]]),
        (2, [None, [[0, 1]], [[0], [1]]]),
        (3, [None, [[0, 1, 2]], [[0, 1], [2]], [[0, 2], [1]]]),
    ):
        m = 1 << n
        for blocks in block_configs:
            denom = rng.choice([5, 19, 1024])
            if blocks is None:
                q = [rng.randint(0, denom) for _ in range(m)]
                q[0] = rng.randint(1, denom)
            else:
                q = _build_block_symmetric_q(n, blocks, denom, rng)
            A = [[q[i ^ j] for j in range(m)] for i in range(m)]
            t_red, t_blue = brute_force_fraction_oracle(A, denom)

            cert = {
                "type": "ramsey_k6_graphon",
                "label": f"selftest_cayley_n{n}",
                "representation": "cayley_xor",
                "m": m,
                "denom": denom,
                "q": q,
                "claimed_factor_2m14_str": "16384",
                "claimed_upper_bound_str": "1",
                "claimed_relation": "<=",
            }
            if blocks is not None:
                cert["verified_bit_blocks"] = blocks
            res = verify_certificate_dict(cert, max_workers=1)
            got_red = Fraction(int(res["N_red"]), int(res["M_denom"]))
            got_blue = Fraction(int(res["N_blue"]), int(res["M_denom"]))
            assert got_red == t_red, f"cayley n={n} blocks={blocks} red mismatch"
            assert got_blue == t_blue, f"cayley n={n} blocks={blocks} blue mismatch"
            assert res["status"] == "PASS"
    print("[PASS] Random cayley_xor n in {1,2,3} (direct & block splits incl. [[0,1],[2]]) match O(m^6) oracle")

    # 4. n=4 (m=16) cross-check: verified_bit_blocks [[0,1],[2,3]] and [[0,2],[1,3]] and [[0,1,2,3]]
    #    against BOTH direct root-fixed cayley_xor AND symmetric_matrix!
    n = 4
    m = 16
    for blocks in ([[0, 1], [2, 3]], [[0, 2], [1, 3]], [[0, 1, 2, 3]]):
        denom = 1000003
        q = _build_block_symmetric_q(n, blocks, denom, rng)
        A = [[q[i ^ j] for j in range(m)] for i in range(m)]

        cert_blk = {
            "type": "ramsey_k6_graphon",
            "label": f"selftest_n4_blk",
            "representation": "cayley_xor",
            "m": m,
            "denom": denom,
            "q": q,
            "verified_bit_blocks": blocks,
            "claimed_factor_2m14_str": "16384",
            "claimed_upper_bound_str": "1",
            "claimed_relation": "<=",
        }
        cert_dir = dict(cert_blk)
        del cert_dir["verified_bit_blocks"]
        cert_sym = {
            "type": "ramsey_k6_graphon",
            "label": "selftest_n4_sym",
            "representation": "symmetric_matrix",
            "m": m,
            "denom": denom,
            "W": A,
            "claimed_factor_2m14_str": "16384",
            "claimed_upper_bound_str": "1",
            "claimed_relation": "<=",
        }
        r_blk = verify_certificate_dict(cert_blk, max_workers=1)
        r_dir = verify_certificate_dict(cert_dir, max_workers=1)
        r_sym = verify_certificate_dict(cert_sym, max_workers=1)
        assert r_blk["N_red"] == r_dir["N_red"] == r_sym["N_red"], f"n=4 blocks={blocks} red mismatch"
        assert r_blk["N_blue"] == r_dir["N_blue"] == r_sym["N_blue"], f"n=4 blocks={blocks} blue mismatch"
    print("[PASS] n=4 (m=16) splits [[0,1],[2,3]], [[0,2],[1,3]], [[0,1,2,3]] match direct Cayley & symmetric_matrix")

    # 5. Live constants/89c.md benchmark reproduction: [Fra2002], [SK2026], [SCIEL2026]
    def make_hamming_cert(label, denom, weights_list, f14_str, ub_str):
        q = [weights_list[bin(z).count("1")] for z in range(1024)]
        return {
            "type": "ramsey_k6_graphon",
            "label": label,
            "representation": "cayley_xor",
            "m": 1024,
            "denom": denom,
            "q": q,
            "verified_bit_blocks": [list(range(10))],
            "claimed_factor_2m14_str": f14_str,
            "claimed_upper_bound_str": ub_str,
            "claimed_relation": "<",
        }

    # [Fra2002]: 51162598917 * 2^-50
    fra_w = [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1]
    res_fra = verify_certificate_dict(make_hamming_cert("Fra2002", 1, fra_w, "0.744513802304", "0.000045441517"))
    assert res_fra["reduced_num"] == "51162598917"
    assert res_fra["reduced_den"] == str(1 << 50)
    assert res_fra["status"] == "PASS"
    print(f"[PASS] [Fra2002] exact match: {res_fra['reduced_num']}/2^50 ({res_fra['elapsed_ms']} ms)")

    # [SK2026]
    sk_w = [1048576, 461327, 0, 1048576, 1048576, 13579, 0, 1048576, 1048576, 0, 799568]
    res_sk = verify_certificate_dict(make_hamming_cert("SK2026", 1 << 20, sk_w, "0.7422548616", "0.000045303642"))
    assert res_sk["reduced_num"] == "180244428715156181493112659521741405180580225001966676111887908798425648907356856409"
    assert res_sk["reduced_den"] == "3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448"
    assert res_sk["status"] == "PASS"
    print(f"[PASS] [SK2026] exact match ({res_sk['elapsed_ms']} ms)")

    # [SCIEL2026]
    sc_w = [1 << 32, 1917548695, 0, 1 << 32, 1 << 32, 0, 81376308, 1 << 32, 1 << 32, 0, 0]
    res_sc = verify_certificate_dict(make_hamming_cert("SCIEL2026", 1 << 32, sc_w, "0.7422042116", "0.000045300551"))
    assert res_sc["reduced_num"] == "67432845284234356713012367110897548622422530589772294031336898680659579871445572986246952507783885816983659288359622409120016266716137"
    assert res_sc["reduced_den"] == "1488565707357402911845015158554633286356257506687627387456491927921949262056238946972039271861787782268441644249633132407878864135402815488"
    assert res_sc["status"] == "PASS"
    print(f"[PASS] [SCIEL2026] exact match: 2^14*c6 = {res_sc['c6_x2p14_30dp_trunc']}... ({res_sc['elapsed_ms']} ms)")

    print("=== ALL V1 SELF-TESTS PASSED ===")


def _print_result(res, as_json=False):
    if as_json:
        print(json.dumps(res, indent=2))
        return
    print(f"STATUS={res['status']}")
    print(f"VERIFIER={res['verifier']}")
    print(f"LABEL={res['label']}")
    print(f"REPRESENTATION={res['representation']}")
    print(f"M={res['m']}")
    print(f"DENOM={res['denom']}")
    print(f"N_RED={res['N_red']}")
    print(f"N_BLUE={res['N_blue']}")
    print(f"N_TOTAL={res['N_total']}")
    print(f"M_DENOM={res['M_denom']}")
    print(f"REDUCED_NUM={res['reduced_num']}")
    print(f"REDUCED_DEN={res['reduced_den']}")
    print(f"C6_30DP_TRUNC={res['c6_30dp_trunc']}")
    print(f"C6_30DP_ROUND={res['c6_30dp_round']}")
    print(f"C6_X2P14_30DP_TRUNC={res['c6_x2p14_30dp_trunc']}")
    print(f"C6_X2P14_30DP_ROUND={res['c6_x2p14_30dp_round']}")
    print(f"CRT_PRIME_COUNT={res['crt_prime_count']}")
    print(f"CHECK_PRIME={res['check_prime']}")
    print(f"CHECK_PRIME_OK={res['check_prime_ok']}")
    print(f"INEQ_FACTOR_2M14={res['ineq_factor_2m14']} ({res['claimed_relation']} {res['claimed_factor_2m14_str']} * 2^-14)")
    print(f"INEQ_UPPER_BOUND={res['ineq_upper_bound']} ({res['claimed_relation']} {res['claimed_upper_bound_str']})")
    print(f"ELAPSED_MS={res['elapsed_ms']}")


def main():
    args = sys.argv[1:]
    if "--self-test" in args:
        run_self_test()
        return 0

    as_json = False
    max_workers = None
    paths = []
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--json":
            as_json = True
        elif a == "--workers":
            i += 1
            if i >= len(args):
                print("ERROR: --workers requires an integer argument", file=sys.stderr)
                return 2
            max_workers = int(args[i])
        elif a.startswith("-"):
            print(f"ERROR: Unknown option {a}", file=sys.stderr)
            return 2
        else:
            paths.append(a)
        i += 1

    if len(paths) != 1:
        print("Usage: verify_89c_py.py [--self-test] [--json] [--workers N] <certificate.json>", file=sys.stderr)
        return 2

    try:
        res = verify_file(paths[0], max_workers=max_workers)
    except Exception as exc:
        if as_json:
            print(json.dumps({"status": "FAIL", "verifier": "V1_python_stdlib", "error": str(exc)}, indent=2))
        else:
            print("STATUS=FAIL")
            print("VERIFIER=V1_python_stdlib")
            print(f"ERROR={exc}")
        return 1

    _print_result(res, as_json=as_json)
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
