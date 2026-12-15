#!/usr/bin/env python3
"""Clean Read-Only Wrappers for Reusable decomposition.ai Lab Engines (Engine Kit v5).

Provides safe, lazy-loaded access to `02_DISCOVERIES/engines/engine-kit/`:
  - `core.gpu_search`: MPS multi-start Riemannian optimization & batched Parallel Tempering
  - `core.algebraic_lift`: Pure-integer LLL, PSLQ/LLL integer-relation & algebraic-number
    recovery, noisy float-to-integer-grid snapping, and vector/tensor automorphism discovery
  - `core.exact_alg`: Exact `GF(p^h)` arithmetic, Fraction RREF/Bareiss/HNF, Hensel lifting,
    apolarity/catalecticants, and linear-matroid base packing over F2/GF(p^h)/Q
"""
from __future__ import annotations

import importlib
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

LAB_ROOT = Path(__file__).resolve().parents[5]
ENGINE_KIT_DIR = LAB_ROOT / "02_DISCOVERIES" / "engines" / "engine-kit"


def ensure_engine_kit_on_path() -> Path:
    """Append engine-kit to sys.path cleanly without shadowing campaign packages."""
    if not ENGINE_KIT_DIR.exists():
        raise FileNotFoundError(f"Engine Kit directory not found at {ENGINE_KIT_DIR}")
    ek_str = str(ENGINE_KIT_DIR)
    if ek_str not in sys.path:
        sys.path.append(ek_str)
    return ENGINE_KIT_DIR


def get_gpu_search() -> Any:
    """Return engine-kit `core.gpu_search` module (spherical + discrete_pt)."""
    ensure_engine_kit_on_path()
    return importlib.import_module("core.gpu_search")


def get_algebraic_lift() -> Any:
    """Return engine-kit `core.algebraic_lift` module (pslq_lll, automorphism, symbolic_sharpen)."""
    ensure_engine_kit_on_path()
    return importlib.import_module("core.algebraic_lift")


def get_exact_alg() -> Any:
    """Return engine-kit `core.exact_alg` module (gf, linalg, apolarity, matroid, hensel, orbits)."""
    ensure_engine_kit_on_path()
    return importlib.import_module("core.exact_alg")


def find_integer_relation(values: Sequence[float], **kwargs: Any) -> Any:
    """Wrapper around engine-kit `core.algebraic_lift.integer_relation` (PSLQ/LLL)."""
    al = get_algebraic_lift()
    return al.integer_relation(list(values), **kwargs)


def lll_reduce(basis: Sequence[Sequence[int]], **kwargs: Any) -> Any:
    """Wrapper around engine-kit pure-integer `core.algebraic_lift.lll_reduce`."""
    al = get_algebraic_lift()
    return al.lll_reduce([list(row) for row in basis], **kwargs)


def snap_floats_to_rationals(
    values: Sequence[float],
    max_denominator: int = 64,
    tol: float = 1e-3,
) -> list[dict[str, Any]]:
    """Snap noisy floats to exact small-denominator rationals with residual diagnostics."""
    out: list[dict[str, Any]] = []
    for v in values:
        fv = float(v)
        frac = Fraction(fv).limit_denominator(int(max_denominator))
        err = abs(fv - float(frac))
        out.append({
            "input": fv,
            "num": frac.numerator,
            "den": frac.denominator,
            "rational": f"{frac.numerator}/{frac.denominator}" if frac.denominator != 1 else str(frac.numerator),
            "abs_err": err,
            "snapped_within_tol": err <= tol,
        })
    return out


def exact_f2_matrix_rank(rows: Sequence[Sequence[int]]) -> int:
    """Compute exact rank over GF(2) using integer bit-row Gaussian elimination."""
    pivots: dict[int, int] = {}
    for row in rows:
        mask = 0
        for idx, bit in enumerate(row):
            if int(bit) & 1:
                mask |= 1 << idx
        while mask:
            lsb = mask & -mask
            col = lsb.bit_length() - 1
            if col in pivots:
                mask ^= pivots[col]
            else:
                pivots[col] = mask
                break
    return len(pivots)


def probe_available_engines() -> dict[str, Any]:
    """Verify read-only importability of all 3 Engine Kit pillars and run minimal checks."""
    status: dict[str, Any] = {
        "engine_kit_exists": ENGINE_KIT_DIR.exists(),
        "modules": {},
    }
    for name, loader in [
        ("gpu_search", get_gpu_search),
        ("algebraic_lift", get_algebraic_lift),
        ("exact_alg", get_exact_alg),
    ]:
        try:
            mod = loader()
            exports = getattr(mod, "__all__", [])
            status["modules"][name] = {
                "available": True,
                "n_exports": len(exports),
                "sample_exports": list(exports)[:8],
            }
        except Exception as exc:
            status["modules"][name] = {"available": False, "error": str(exc)}

    # Smoke check LLL + GF(2) rank + rational snap
    try:
        al = get_algebraic_lift()
        red = al.lll_reduce([[1, 1, 1], [-1, 0, 2], [3, 5, 6]])
        status["lll_smoke_ok"] = bool(al.is_lll_reduced(red))
    except Exception as exc:
        status["lll_smoke_ok"] = False
        status["lll_error"] = str(exc)

    status["f2_rank_smoke_ok"] = exact_f2_matrix_rank([[1, 0, 1], [0, 1, 1], [1, 1, 0]]) == 2
    snap = snap_floats_to_rationals([0.33333, -0.12501, 0.70710678], max_denominator=16, tol=1e-3)
    status["rational_snap_smoke_ok"] = snap[0]["rational"] == "1/3" and snap[1]["rational"] == "-1/8"
    return status


__all__ = [
    "ENGINE_KIT_DIR",
    "ensure_engine_kit_on_path",
    "get_gpu_search",
    "get_algebraic_lift",
    "get_exact_alg",
    "find_integer_relation",
    "lll_reduce",
    "snap_floats_to_rationals",
    "exact_f2_matrix_rank",
    "probe_available_engines",
]
