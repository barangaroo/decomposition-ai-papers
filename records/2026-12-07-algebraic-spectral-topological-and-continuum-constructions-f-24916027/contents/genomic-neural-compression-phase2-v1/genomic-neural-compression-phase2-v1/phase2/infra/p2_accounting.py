#!/usr/bin/env python3
"""Phase 2 Strict Information, Compute-Ledger, and Capability-Taxonomy Accounting.

Extends (by read-only import; NEVER modifying) Phase 1's hardened
`harness/bit_accounting.py` and `verify/test_bit_accounting_tamper.py` with:
  1. Section 8 Fixed Reference Environment checks (Python 3.12.13, PyTorch 2.15.0,
     Apple M5 Max MPS, `PYTORCH_ENABLE_MPS_FALLBACK=0`, archive magic `GMDL02`).
  2. Explicit split reporting of:
       - `shared_decoder_code_bits` (raw, canonical, zlib, lzma, min code bits)
       - `marginal_genome_bits` (raw, coded, precision, architecture, constants,
         lookup tables, `ceil(log2(K_search))` search/seed selection bits)
       - `total_executable_bits` (both additive and joint `GMDL02` archive)
  3. Mandatory `ComputeLedger` (train steps/FLOPs/wall-time, search candidates,
     live-measured `reconstruct_ms` and `infer_ms`, adaptation steps/examples/FLOPs,
     and meta-training cost if any — zero hidden search or optimization!).
  4. Mandatory Section 7 `CapabilityTag` enum with automatic non-conflation
     enforcement (e.g., `ZERO_TRAINING_EXACT_CAPABILITY` requires zero training,
     zero search, and zero adaptation steps).
  5. Dual independent AST anti-smuggling audit (`audit_decoder_source` AND
     `audit_decoder_ast`, blocking `E1-E11`, `ord`/`chr`/`bytearray`/`.encode`/
     `bytes(str,...)`) + clean-room subprocess determinism (`PYTHONHASHSEED=0` vs `42`)
     for BOTH static network generators (`account_p2_model`) AND generative
     learning / plasticity rules (`account_p2_learning_rule`).
"""
from __future__ import annotations

import dataclasses
import hashlib
import json
import lzma
import math
import os
import platform
import struct
import subprocess
import sys
import tempfile
import time
import types
import zlib
from dataclasses import asdict, dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Callable

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import torch
import torch.nn as nn

from harness.bit_accounting import (
    AuditViolationError,
    BitAccountingReport,
    _make_safe_builtins,
    account_model,
    audit_decoder_source,
    canonicalize_source,
    clean_room_reconstruct,
    combinatorial_sparsity_lower_bound_bits,
    decode_genome_payload,
    encode_genome_payload,
    pack_tensor_record,
    pack_tensor_stream,
    pack_uint_bits,
    plug_in_shannon_entropy_bits,
    quantize_kmeans,
    quantize_sparse_pruned,
    quantize_uniform_symmetric,
    serialize_raw_tensor,
    state_dict_sha256,
    unpack_uint_bits,
    verify_cross_process_determinism,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast


GMDL02_MAGIC = b"GMDL02"

REFERENCE_ENV: dict[str, Any] = {
    "python_version": "3.12.13",
    "torch_version": "2.15.0",
    "device_family": "Apple M5 Max MPS",
    "archive_format": "GMDL02",
    "mps_fallback_expected": "0",
}


class CapabilityTag(str, Enum):
    """Mandatory Section 7 capability classification preventing claim conflation."""

    GENERATES_ARCHITECTURE = "GENERATES_ARCHITECTURE"
    GENERATES_TRAINED_PARAMS = "GENERATES_TRAINED_PARAMS"
    GENERATES_LEARNING_RULE = "GENERATES_LEARNING_RULE"
    ZERO_TRAINING_EXACT_CAPABILITY = "ZERO_TRAINING_EXACT_CAPABILITY"
    AUTONOMOUS_ADAPTATION = "AUTONOMOUS_ADAPTATION"


@dataclass
class ComputeLedger:
    """Mandatory Section 8 compute & search honesty ledger (zero hidden compute)."""

    train_steps: int = 0
    train_flops_est: float = 0.0
    search_candidates_evaluated: int = 1
    train_wall_sec: float = 0.0
    reconstruct_ms: float = 0.0
    infer_ms: float = 0.0
    adapt_steps: int = 0
    adapt_examples: int = 0
    adapt_flops_est: float = 0.0
    meta_train_steps: int = 0
    meta_train_flops_est: float = 0.0

    def validate(self) -> list[str]:
        errs: list[str] = []
        if self.train_steps < 0 or self.adapt_steps < 0 or self.adapt_examples < 0 or self.meta_train_steps < 0:
            errs.append("Negative step/example count in ComputeLedger")
        if self.search_candidates_evaluated < 1:
            errs.append(f"search_candidates_evaluated must be >= 1, got {self.search_candidates_evaluated}")
        if (
            self.train_flops_est < 0.0
            or self.train_wall_sec < 0.0
            or self.reconstruct_ms < 0.0
            or self.infer_ms < 0.0
            or self.adapt_flops_est < 0.0
            or self.meta_train_flops_est < 0.0
        ):
            errs.append("Negative FLOP/timing value in ComputeLedger")
        if self.train_steps > 0 and self.train_flops_est <= 0.0:
            errs.append("train_steps > 0 requires a positive train_flops_est estimate")
        if self.adapt_steps > 0 and self.adapt_flops_est <= 0.0:
            errs.append("adapt_steps > 0 requires a positive adapt_flops_est estimate")
        if self.meta_train_steps > 0 and self.meta_train_flops_est <= 0.0:
            errs.append("meta_train_steps > 0 requires a positive meta_train_flops_est estimate")
        return errs

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class MarginalBitBreakdown:
    """Explicit marginal genome bit components (Section 8)."""

    precision_bits: int = 0
    architecture_bits: int = 0
    constants_bits: int = 0
    lookup_table_bits: int = 0
    extra_breakdown: dict[str, int] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return {
            "precision_bits": int(self.precision_bits),
            "architecture_bits": int(self.architecture_bits),
            "constants_bits": int(self.constants_bits),
            "lookup_table_bits": int(self.lookup_table_bits),
            **{k: int(v) for k, v in self.extra_breakdown.items()},
        }


def check_reference_env() -> dict[str, Any]:
    """Audit live runtime against Section 8 fixed reference environment."""
    py_ver = platform.python_version()
    torch_ver = torch.__version__.split("+")[0]
    mps_avail = bool(hasattr(torch.backends, "mps") and torch.backends.mps.is_available())
    fb = os.environ.get("PYTORCH_ENABLE_MPS_FALLBACK", "")
    matches = (
        py_ver == REFERENCE_ENV["python_version"]
        and torch_ver == REFERENCE_ENV["torch_version"]
        and mps_avail
    )
    return {
        "reference": dict(REFERENCE_ENV),
        "observed": {
            "python_version": py_ver,
            "torch_version": torch_ver,
            "mps_available": mps_avail,
            "mps_fallback_env": fb,
            "machine": platform.machine(),
            "platform": platform.platform(),
        },
        "matches_reference_env": matches,
        "mps_fallback_disabled": fb == "0",
    }


def encode_gmdl02_archive(
    canonical_decoder_source: str,
    genome_bytes: bytes,
    capability: CapabilityTag,
    method_name: str,
    task_name: str,
) -> bytes:
    """Build deterministic self-contained GMDL02 executable archive."""
    dec_bytes = canonical_decoder_source.encode("utf-8")
    meta = json.dumps(
        {
            "fmt": "GMDL02",
            "cap": capability.value,
            "m": method_name,
            "t": task_name,
        },
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")
    return (
        GMDL02_MAGIC
        + struct.pack("<HII", len(meta), len(dec_bytes), len(genome_bytes))
        + meta
        + dec_bytes
        + genome_bytes
    )


def _min_coded_bits(raw: bytes) -> dict[str, int]:
    raw_b = len(raw) * 8
    zlib_b = len(zlib.compress(raw, level=9)) * 8
    lzma_b = len(lzma.compress(raw, preset=9)) * 8
    return {
        "raw_bits": raw_b,
        "zlib_bits": zlib_b,
        "lzma_bits": lzma_b,
        "coded_bits": min(raw_b, zlib_b, lzma_b),
    }


def _format_tamper_issues(tamper_ast: Any) -> list[str]:
    """Safely format AuditReport.issues from verify/test_bit_accounting_tamper.py."""
    issues = getattr(tamper_ast, "issues", None)
    if issues is None:
        return [str(v) for v in getattr(tamper_ast, "violations", [])]
    out: list[str] = []
    for item in issues:
        gate = getattr(item, "gate", "AST")
        code = getattr(item, "code", "VIOLATION")
        msg = getattr(item, "message", str(item))
        out.append(f"[{gate}/{code}] {msg}")
    return out


def _validate_capability_non_conflation(
    capability: CapabilityTag,
    ledger: ComputeLedger,
    uses_prng_basis: bool,
    allow_prng_basis: bool,
) -> list[str]:
    errs: list[str] = []
    if not isinstance(capability, CapabilityTag):
        errs.append(f"Invalid capability tag (must be CapabilityTag enum): {capability!r}")
        return errs

    if uses_prng_basis and not allow_prng_basis:
        errs.append("PRNG projection basis is forbidden in Phase 2 mechanisms (set allow_prng_basis=True only for PRNG controls)")

    if capability == CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY:
        if ledger.train_steps != 0 or ledger.train_flops_est != 0.0:
            errs.append(
                f"NON_CONFLATION_VIOLATION: ZERO_TRAINING_EXACT_CAPABILITY cannot have train_steps={ledger.train_steps} or train_flops_est={ledger.train_flops_est}"
            )
        if ledger.meta_train_steps != 0 or ledger.meta_train_flops_est != 0.0:
            errs.append(
                f"NON_CONFLATION_VIOLATION: ZERO_TRAINING_EXACT_CAPABILITY cannot have meta_train_steps={ledger.meta_train_steps}"
            )
        if ledger.adapt_steps != 0 or ledger.adapt_examples != 0:
            errs.append(
                f"NON_CONFLATION_VIOLATION: ZERO_TRAINING_EXACT_CAPABILITY cannot have adapt_steps={ledger.adapt_steps}"
            )
        if ledger.search_candidates_evaluated > 1:
            errs.append(
                f"NON_CONFLATION_VIOLATION: ZERO_TRAINING_EXACT_CAPABILITY cannot hide discrete search (search_candidates_evaluated={ledger.search_candidates_evaluated} > 1)"
            )
    elif capability == CapabilityTag.AUTONOMOUS_ADAPTATION:
        if ledger.adapt_steps <= 0 or ledger.adapt_examples <= 0:
            errs.append(
                "NON_CONFLATION_VIOLATION: AUTONOMOUS_ADAPTATION requires adapt_steps > 0 and adapt_examples > 0"
            )
        if ledger.train_steps > 0:
            errs.append(
                "NON_CONFLATION_VIOLATION: AUTONOMOUS_ADAPTATION must have target-task train_steps == 0 (log any upstream meta-optimization under meta_train_steps)"
            )
    return errs


@dataclass
class P2AccountingReport:
    """Complete Phase 2 information, compute-ledger, and clean-room verification report."""

    passed: bool
    archive_format: str
    method_name: str
    task_name: str
    capability_tag: str
    reference_env: dict[str, Any]
    # Shared decoder bits (amortized across tasks for universal decoders)
    shared_decoder_raw_disk_bits: int
    shared_decoder_canonical_bits: int
    shared_decoder_zlib_bits: int
    shared_decoder_lzma_bits: int
    shared_decoder_code_bits: int
    # Marginal genome bits (paid per task/instance)
    marginal_genome_raw_bits: int
    marginal_genome_coded_bits: int
    search_selection_bits: int
    marginal_genome_total_bits: int
    marginal_breakdown: dict[str, int]
    # Total executable bits (additive & joint GMDL02 archive)
    total_executable_additive_bits: int
    gmdl02_archive_raw_bits: int
    gmdl02_archive_coded_bits: int
    total_executable_bits: int
    # Anti-cheat, PRNG, determinism, and parity
    uses_prng_basis: bool
    dual_ast_passed: bool
    cross_process_deterministic: bool
    reference_param_count: int
    reconstructed_param_count: int
    max_weight_abs_err: float
    max_forward_abs_err: float
    sha256_decoder: str
    sha256_genome: str
    sha256_gmdl02_archive: str
    # Mandatory Section 8 compute ledger
    compute_ledger: dict[str, Any]
    # Diagnostics & errors
    ast_diagnostics: dict[str, Any]
    errors: list[str]
    warnings: list[str]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _measure_reconstruct_and_infer_ms(
    decoder_source: str,
    genome_bytes: bytes,
    probe_inputs: torch.Tensor | tuple[torch.Tensor, ...],
    device: str = "cpu",
    forward_fn: Callable[[nn.Module, Any], Any] | None = None,
) -> tuple[float, float]:
    t0 = time.perf_counter()
    model, _ = clean_room_reconstruct(decoder_source, genome_bytes, device=device, strict_audit=True)
    reconstruct_ms = (time.perf_counter() - t0) * 1000.0
    model.eval()
    dev = torch.device(device)
    t1 = time.perf_counter()
    with torch.no_grad():
        if forward_fn is not None:
            _ = forward_fn(model, probe_inputs)
        elif isinstance(probe_inputs, tuple):
            _ = model(*(x.to(dev) if isinstance(x, torch.Tensor) else x for x in probe_inputs))
        else:
            _ = model(probe_inputs.to(dev))
    if dev.type == "mps":
        torch.mps.synchronize()
    infer_ms = (time.perf_counter() - t1) * 1000.0
    return round(reconstruct_ms, 3), round(infer_ms, 3)


def account_p2_model(
    method_name: str,
    task_name: str,
    capability: CapabilityTag,
    decoder_source: str,
    genome_bytes: bytes,
    reference_model: nn.Module,
    probe_inputs: torch.Tensor | tuple[torch.Tensor, ...],
    compute_ledger: ComputeLedger,
    *,
    marginal_breakdown: MarginalBitBreakdown | dict[str, int] | None = None,
    n_search_trials: int = 1,
    n_seeds_searched: int | None = None,
    uses_prng_basis: bool = False,
    allow_prng_basis: bool = False,
    prng_seed_bits: int = 0,
    prng_basis_elements: int = 0,
    device: str = "cpu",
    atol: float = 1e-5,
    weight_atol: float = 1e-6,
    verify_subprocess: bool = True,
    forward_fn: Callable[[nn.Module, Any], Any] | None = None,
) -> P2AccountingReport:
    """Full Phase 2 accounting & clean-room verification for static/generated neural models."""
    errors: list[str] = []
    warnings: list[str] = []
    ref_env = check_reference_env()
    if not ref_env["mps_fallback_disabled"]:
        warnings.append("PYTORCH_ENABLE_MPS_FALLBACK is not set to '0'")

    # 1. Sync k_search BEFORE validating ComputeLedger & Section 7 non-conflation (closes F3!)
    ledger = dataclasses.replace(compute_ledger)
    k_search = max(
        int(n_search_trials),
        int(n_seeds_searched or 1),
        int(ledger.search_candidates_evaluated),
    )
    ledger.search_candidates_evaluated = k_search
    errors.extend(ledger.validate())
    errors.extend(_validate_capability_non_conflation(capability, ledger, uses_prng_basis, allow_prng_basis))

    # 2. Dual independent AST anti-smuggling check (Phase 1 bit_accounting + tamper AST; closes F1!)
    ba_ast = audit_decoder_source(decoder_source)
    tamper_ast = audit_decoder_ast(decoder_source)
    dual_ast_ok = bool(ba_ast["passed"]) and bool(tamper_ast.passed)
    if not ba_ast["passed"]:
        errors.append("bit_accounting AST audit failed: " + "; ".join(ba_ast["violations"]))
    if not tamper_ast.passed:
        errors.append("tamper AST audit failed: " + "; ".join(_format_tamper_issues(tamper_ast)))

    # 3. Run Phase 1 hardened account_model (clean-room replay + subprocess determinism)

    bd_dict = (
        marginal_breakdown.to_dict()
        if isinstance(marginal_breakdown, MarginalBitBreakdown)
        else ({k: int(v) for k, v in marginal_breakdown.items()} if marginal_breakdown else {})
    )
    base_rep: BitAccountingReport = account_model(
        method_name=method_name,
        task_name=task_name,
        decoder_source=decoder_source,
        genome_bytes=genome_bytes,
        reference_model=reference_model,
        probe_inputs=probe_inputs,
        n_search_trials=n_search_trials,
        n_seeds_searched=n_seeds_searched,
        n_candidates_evaluated=k_search,
        uses_prng_basis=uses_prng_basis,
        prng_seed_bits=prng_seed_bits,
        prng_basis_elements=prng_basis_elements,
        parametric_breakdown=bd_dict,
        device=device,
        atol=atol,
        weight_atol=weight_atol,
        strict_decoder_audit=True,
        verify_subprocess=verify_subprocess,
        forward_fn=forward_fn,
    )
    errors.extend(base_rep.errors)
    warnings.extend(ba_ast.get("warnings", []))
    warnings.extend(getattr(base_rep, "warnings", []))

    # 4. Live-measure reconstruct_ms & infer_ms if clean-room succeeded
    if base_rep.passed and dual_ast_ok:
        try:
            rec_ms, inf_ms = _measure_reconstruct_and_infer_ms(
                decoder_source, genome_bytes, probe_inputs, device=device, forward_fn=forward_fn
            )
            ledger.reconstruct_ms = rec_ms
            ledger.infer_ms = inf_ms
        except Exception as exc:
            errors.append(f"Live timing probe failed: {exc}")

    # 5. Compute exact GMDL02 archive and split shared-vs-marginal bit budgets
    canonical_src = ba_ast.get("canonical_source") or ""
    gmdl02 = encode_gmdl02_archive(canonical_src, genome_bytes, capability, method_name, task_name)
    gmdl02_bits = _min_coded_bits(gmdl02)
    sel_bits = int(math.ceil(math.log2(max(1, k_search))))
    marginal_total = int(base_rep.genome_coded_bits) + sel_bits
    total_additive = int(base_rep.decoder_code_bits) + marginal_total
    total_joint = int(gmdl02_bits["coded_bits"]) + sel_bits

    # Deduplicate errors while preserving order
    errors = list(dict.fromkeys(errors))
    passed = (
        len(errors) == 0
        and base_rep.passed
        and dual_ast_ok
        and (base_rep.cross_process_deterministic is True if verify_subprocess else True)
    )

    return P2AccountingReport(
        passed=passed,
        archive_format="GMDL02",
        method_name=method_name,
        task_name=task_name,
        capability_tag=capability.value,
        reference_env=ref_env,
        shared_decoder_raw_disk_bits=len(decoder_source.encode("utf-8")) * 8,
        shared_decoder_canonical_bits=int(base_rep.decoder_raw_bits),
        shared_decoder_zlib_bits=int(base_rep.decoder_zlib_bits),
        shared_decoder_lzma_bits=int(base_rep.decoder_lzma_bits),
        shared_decoder_code_bits=int(base_rep.decoder_code_bits),
        marginal_genome_raw_bits=int(base_rep.genome_raw_bits),
        marginal_genome_coded_bits=int(base_rep.genome_coded_bits),
        search_selection_bits=sel_bits,
        marginal_genome_total_bits=marginal_total,
        marginal_breakdown=bd_dict,
        total_executable_additive_bits=total_additive,
        gmdl02_archive_raw_bits=int(gmdl02_bits["raw_bits"]),
        gmdl02_archive_coded_bits=int(gmdl02_bits["coded_bits"]),
        total_executable_bits=total_joint,
        uses_prng_basis=bool(uses_prng_basis),
        dual_ast_passed=dual_ast_ok,
        cross_process_deterministic=bool(base_rep.cross_process_deterministic is True),
        reference_param_count=int(base_rep.reference_param_count),
        reconstructed_param_count=int(base_rep.reconstructed_param_count),
        max_weight_abs_err=float(base_rep.max_weight_abs_err),
        max_forward_abs_err=float(base_rep.max_forward_abs_err),
        sha256_decoder=base_rep.sha256_decoder,
        sha256_genome=base_rep.sha256_genome,
        sha256_gmdl02_archive=hashlib.sha256(gmdl02).hexdigest(),
        compute_ledger=ledger.to_dict(),
        ast_diagnostics={
            "total_str_literal_chars": int(ba_ast["total_str_literal_chars"]),
            "total_numeric_literals": int(ba_ast["total_numeric_literals"]),
            "nontrivial_float_literals": int(ba_ast["nontrivial_float_literals"]),
            "max_container_payload_bits": int(ba_ast["max_container_payload_bits"]),
            "tamper_ast_passed": bool(tamper_ast.passed),
        },
        errors=errors,
        warnings=list(dict.fromkeys(warnings)),
    )


def clean_room_reconstruct_any(
    decoder_source: str,
    genome_bytes: bytes,
    device: str = "cpu",
    strict_audit: bool = True,
) -> tuple[Any, dict[str, Any]]:
    """Sandboxed clean-room reconstructor accepting nn.Module OR callable learning-rule objects."""
    ba_ast = audit_decoder_source(decoder_source)
    tamper_ast = audit_decoder_ast(decoder_source)
    if strict_audit and (not ba_ast["passed"] or not tamper_ast.passed):
        raise AuditViolationError(
            "Decoder failed dual AST anti-cheat audit: "
            + "; ".join(ba_ast["violations"] + _format_tamper_issues(tamper_ast))
        )
    mod = types.ModuleType("clean_room_p2_rule")
    mod.__dict__["__builtins__"] = _make_safe_builtins()
    exec(compile(decoder_source, "<clean_room_p2_rule>", "exec"), mod.__dict__)
    fn = getattr(mod, "reconstruct", None) or getattr(mod, "decode", None)
    if fn is None or not callable(fn):
        raise AuditViolationError("Decoder must expose top-level reconstruct(genome_bytes, device='cpu')")
    try:
        obj = fn(genome_bytes, device=device)
    except TypeError:
        obj = fn(genome_bytes)
    if not (isinstance(obj, nn.Module) or callable(obj) or hasattr(obj, "adapt_and_predict")):
        raise AuditViolationError(
            f"reconstruct() must return nn.Module, callable, or object with .adapt_and_predict(), got {type(obj).__name__}"
        )
    return obj, ba_ast


def account_p2_learning_rule(
    method_name: str,
    task_name: str,
    capability: CapabilityTag,
    decoder_source: str,
    genome_bytes: bytes,
    reference_adapt_predict_fn: Callable[[dict[str, torch.Tensor]], torch.Tensor],
    probe_episode: dict[str, torch.Tensor],
    compute_ledger: ComputeLedger,
    *,
    marginal_breakdown: MarginalBitBreakdown | dict[str, int] | None = None,
    n_search_trials: int = 1,
    n_seeds_searched: int | None = None,
    uses_prng_basis: bool = False,
    allow_prng_basis: bool = False,
    device: str = "cpu",
    atol: float = 1e-5,
    verify_subprocess: bool = True,
) -> P2AccountingReport:
    """Clean-room accounting & determinism verification for generative learning/plasticity rules.

    The standalone decoder must define `reconstruct(genome_bytes, device='cpu')` returning
    either a callable `learner(episode_dict) -> query_pred_tensor` or an object with an
    `.adapt_and_predict(episode_dict) -> query_pred_tensor` method.
    """
    errors: list[str] = []
    warnings: list[str] = []
    ref_env = check_reference_env()
    if capability not in (CapabilityTag.GENERATES_LEARNING_RULE, CapabilityTag.AUTONOMOUS_ADAPTATION):
        errors.append(
            f"account_p2_learning_rule requires GENERATES_LEARNING_RULE or AUTONOMOUS_ADAPTATION, got {capability}"
        )

    ledger = dataclasses.replace(compute_ledger)
    k_search = max(
        int(n_search_trials),
        int(n_seeds_searched or 1),
        int(ledger.search_candidates_evaluated),
    )
    ledger.search_candidates_evaluated = k_search
    errors.extend(ledger.validate())
    errors.extend(_validate_capability_non_conflation(capability, ledger, uses_prng_basis, allow_prng_basis))

    ba_ast = audit_decoder_source(decoder_source)
    tamper_ast = audit_decoder_ast(decoder_source)
    dual_ast_ok = bool(ba_ast["passed"]) and bool(tamper_ast.passed)
    if not ba_ast["passed"]:
        errors.append("bit_accounting AST audit failed: " + "; ".join(ba_ast["violations"]))
    if not tamper_ast.passed:
        errors.append("tamper AST audit failed: " + "; ".join(_format_tamper_issues(tamper_ast)))

    bd_dict = (
        marginal_breakdown.to_dict()
        if isinstance(marginal_breakdown, MarginalBitBreakdown)
        else ({k: int(v) for k, v in marginal_breakdown.items()} if marginal_breakdown else {})
    )

    cpu_episode = {k: v.detach().cpu().clone() if isinstance(v, torch.Tensor) else v for k, v in probe_episode.items()}
    max_fwd_err = float("inf")
    det_ok = False
    ref_params = 0
    rec_params = 0

    if dual_ast_ok:
        try:
            t0 = time.perf_counter()
            reconstructed, _ = clean_room_reconstruct_any(decoder_source, genome_bytes, device="cpu", strict_audit=True)
            ledger.reconstruct_ms = round((time.perf_counter() - t0) * 1000.0, 3)

            if isinstance(reconstructed, nn.Module):
                rec_params = int(sum(p.numel() for p in reconstructed.parameters()))

            ep_for_ref = {k: v.clone() if isinstance(v, torch.Tensor) else v for k, v in cpu_episode.items()}
            ep_for_rec = {k: v.clone() if isinstance(v, torch.Tensor) else v for k, v in cpu_episode.items()}
            with torch.no_grad():
                ref_out = reference_adapt_predict_fn(ep_for_ref).detach().cpu().to(torch.float32)
                t1 = time.perf_counter()
                if hasattr(reconstructed, "adapt_and_predict"):
                    rec_out = reconstructed.adapt_and_predict(ep_for_rec)
                else:
                    rec_out = reconstructed(ep_for_rec)
                ledger.infer_ms = round((time.perf_counter() - t1) * 1000.0, 3)
                rec_out = rec_out.detach().cpu().to(torch.float32)

            if ref_out.shape != rec_out.shape:
                errors.append(f"Learning-rule output shape mismatch: {tuple(ref_out.shape)} vs {tuple(rec_out.shape)}")
            elif not torch.isfinite(rec_out).all().item():
                errors.append("Learning-rule reconstructed output contains NaN/Inf")
            else:
                max_fwd_err = float((ref_out - rec_out).abs().max().item())
                if max_fwd_err > atol:
                    errors.append(f"Learning-rule output parity mismatch: max_abs_err={max_fwd_err:.3e} > {atol}")
        except Exception as exc:
            errors.append(f"Learning-rule clean-room replay failed: {exc}")

    # Cross-process determinism across PYTHONHASHSEED=0 vs 42 on probe_episode
    if verify_subprocess and dual_ast_ok and len(errors) == 0:
        runner_code = r"""
import hashlib, importlib.util, sys, torch
dec_path, gen_path, ep_path = sys.argv[1], sys.argv[2], sys.argv[3]
spec = importlib.util.spec_from_file_location("cr_rule", dec_path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
fn = getattr(mod, "reconstruct", None) or getattr(mod, "decode", None)
obj = fn(open(gen_path, "rb").read(), device="cpu")
ep = torch.load(ep_path, map_location="cpu", weights_only=True)
with torch.no_grad():
    out = obj.adapt_and_predict(ep) if hasattr(obj, "adapt_and_predict") else obj(ep)
arr = out.detach().cpu().contiguous().to(torch.float32).numpy().tobytes()
print(hashlib.sha256(arr).hexdigest())
"""
        try:
            with tempfile.TemporaryDirectory(prefix="gnc_p2_rule_") as td:
                td_p = Path(td)
                dec_p = td_p / "dec.py"
                gen_p = td_p / "gen.bin"
                ep_p = td_p / "ep.pt"
                run_p = td_p / "run.py"
                dec_p.write_text(decoder_source, encoding="utf-8")
                gen_p.write_bytes(genome_bytes)
                torch.save(cpu_episode, ep_p)
                run_p.write_text(runner_code, encoding="utf-8")
                hashes = []
                for hseed in ("0", "42"):
                    env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
                    env["PYTHONHASHSEED"] = hseed
                    proc = subprocess.run(
                        [sys.executable, "-I", str(run_p), str(dec_p), str(gen_p), str(ep_p)],
                        capture_output=True,
                        text=True,
                        env=env,
                        timeout=30,
                        check=False,
                    )
                    if proc.returncode != 0:
                        errors.append(f"Rule subprocess failed (HASHSEED={hseed}): {proc.stderr.strip()}")
                        break
                    hashes.append(proc.stdout.strip())
                if len(hashes) == 2:
                    det_ok = hashes[0] == hashes[1]
                    if not det_ok:
                        errors.append(f"Learning-rule non-deterministic across PYTHONHASHSEED: {hashes}")
        except Exception as exc:
            errors.append(f"Rule subprocess determinism check error: {exc}")

    canonical_src = ba_ast.get("canonical_source") or ""
    gen_bits = _min_coded_bits(genome_bytes)
    gmdl02 = encode_gmdl02_archive(canonical_src, genome_bytes, capability, method_name, task_name)
    gmdl02_bits = _min_coded_bits(gmdl02)
    sel_bits = int(math.ceil(math.log2(max(1, k_search))))
    marginal_total = int(gen_bits["coded_bits"]) + sel_bits
    total_additive = int(ba_ast["decoder_code_bits"]) + marginal_total
    total_joint = int(gmdl02_bits["coded_bits"]) + sel_bits

    errors = list(dict.fromkeys(errors))
    passed = len(errors) == 0 and dual_ast_ok and (det_ok if verify_subprocess else True)

    return P2AccountingReport(
        passed=passed,
        archive_format="GMDL02",
        method_name=method_name,
        task_name=task_name,
        capability_tag=capability.value,
        reference_env=ref_env,
        shared_decoder_raw_disk_bits=len(decoder_source.encode("utf-8")) * 8,
        shared_decoder_canonical_bits=int(ba_ast["decoder_raw_bits"]),
        shared_decoder_zlib_bits=int(ba_ast["decoder_zlib_bits"]),
        shared_decoder_lzma_bits=int(ba_ast["decoder_lzma_bits"]),
        shared_decoder_code_bits=int(ba_ast["decoder_code_bits"]),
        marginal_genome_raw_bits=int(gen_bits["raw_bits"]),
        marginal_genome_coded_bits=int(gen_bits["coded_bits"]),
        search_selection_bits=sel_bits,
        marginal_genome_total_bits=marginal_total,
        marginal_breakdown=bd_dict,
        total_executable_additive_bits=total_additive,
        gmdl02_archive_raw_bits=int(gmdl02_bits["raw_bits"]),
        gmdl02_archive_coded_bits=int(gmdl02_bits["coded_bits"]),
        total_executable_bits=total_joint,
        uses_prng_basis=bool(uses_prng_basis),
        dual_ast_passed=dual_ast_ok,
        cross_process_deterministic=det_ok,
        reference_param_count=ref_params,
        reconstructed_param_count=rec_params,
        max_weight_abs_err=0.0,
        max_forward_abs_err=float(max_fwd_err) if math.isfinite(max_fwd_err) else -1.0,
        sha256_decoder=hashlib.sha256(canonical_src.encode("utf-8")).hexdigest(),
        sha256_genome=hashlib.sha256(genome_bytes).hexdigest(),
        sha256_gmdl02_archive=hashlib.sha256(gmdl02).hexdigest(),
        compute_ledger=ledger.to_dict(),
        ast_diagnostics={
            "total_str_literal_chars": int(ba_ast["total_str_literal_chars"]),
            "total_numeric_literals": int(ba_ast["total_numeric_literals"]),
            "nontrivial_float_literals": int(ba_ast["nontrivial_float_literals"]),
            "max_container_payload_bits": int(ba_ast["max_container_payload_bits"]),
            "tamper_ast_passed": bool(tamper_ast.passed),
        },
        errors=errors,
        warnings=list(dict.fromkeys(warnings)),
    )


def run_p2_accounting_selftest() -> dict[str, Any]:
    """Verify GMDL02 accounting, non-conflation guards, and learning-rule replay."""
    # 1. Exact zero-training parity circuit decoder (8-bit genome!)
    dec_exact = r"""
import torch
import torch.nn as nn

class _ExactParity(nn.Module):
    def __init__(self, n):
        super().__init__()
        self.n = int(n)
        self.register_buffer("w", torch.ones(1, self.n, dtype=torch.float32))
    def forward(self, x):
        b = 1.0 - 2.0 * x
        return (0.5 * (1.0 - torch.prod(b, dim=-1, keepdim=True)))

def reconstruct(genome_bytes, device="cpu"):
    n = int(genome_bytes[0])
    return _ExactParity(n).to(device)
"""
    gb_exact = bytes([8])
    ref_exact, _ = clean_room_reconstruct(dec_exact, gb_exact, device="cpu")
    probe_x = torch.randint(0, 2, (16, 8), dtype=torch.float32)

    rep_ok = account_p2_model(
        method_name="selftest_exact_parity",
        task_name="boolean_parity_8",
        capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        decoder_source=dec_exact,
        genome_bytes=gb_exact,
        reference_model=ref_exact,
        probe_inputs=probe_x,
        compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=8),
        verify_subprocess=True,
    )
    assert rep_ok.passed and rep_ok.cross_process_deterministic and rep_ok.max_forward_abs_err == 0.0, rep_ok.errors

    # 2. Non-conflation guard MUST reject ZERO_TRAINING_EXACT_CAPABILITY with train_steps > 0!
    rep_bad_conflate = account_p2_model(
        method_name="selftest_conflate_fail",
        task_name="boolean_parity_8",
        capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
        decoder_source=dec_exact,
        genome_bytes=gb_exact,
        reference_model=ref_exact,
        probe_inputs=probe_x,
        compute_ledger=ComputeLedger(train_steps=100, train_flops_est=1e6, search_candidates_evaluated=1),
        verify_subprocess=False,
    )
    assert not rep_bad_conflate.passed and any("NON_CONFLATION_VIOLATION" in e for e in rep_bad_conflate.errors)

    # 3. Learning-rule / autonomous adaptation clean-room replay (Hebbian 1-step ridge rule)
    dec_rule = r"""
import torch

class _HebbRule:
    def __init__(self, lam):
        self.lam = float(lam)
    def adapt_and_predict(self, ep):
        xs = ep["support_x"]
        ys = ep["support_y"]
        xq = ep["query_x"]
        d = xs.shape[-1]
        gram = xs.T @ xs + self.lam * torch.eye(d, dtype=xs.dtype, device=xs.device)
        w = torch.linalg.solve(gram, xs.T @ ys)
        return xq @ w

def reconstruct(genome_bytes, device="cpu"):
    lam = float(genome_bytes[0]) / 16.0
    return _HebbRule(lam)
"""
    gb_rule = bytes([4])  # lam = 0.25
    ref_rule, _ = clean_room_reconstruct_any(dec_rule, gb_rule, device="cpu")
    torch.manual_seed(0)
    ep = {
        "support_x": torch.randn(16, 4),
        "support_y": torch.randn(16, 1),
        "query_x": torch.randn(8, 4),
    }
    rep_rule = account_p2_learning_rule(
        method_name="selftest_hebb_ridge",
        task_name="heldout_regression",
        capability=CapabilityTag.AUTONOMOUS_ADAPTATION,
        decoder_source=dec_rule,
        genome_bytes=gb_rule,
        reference_adapt_predict_fn=ref_rule.adapt_and_predict,
        probe_episode=ep,
        compute_ledger=ComputeLedger(adapt_steps=1, adapt_examples=16, adapt_flops_est=4096.0),
        marginal_breakdown=MarginalBitBreakdown(constants_bits=8),
        verify_subprocess=True,
    )
    assert rep_rule.passed and rep_rule.cross_process_deterministic and rep_rule.max_forward_abs_err == 0.0, rep_rule.errors

    # 4. E11 chunked ord() attack MUST still be rejected by dual AST audit!
    dec_e11 = (
        "import torch\n"
        f"P = {['a b c d e f g h i j k l m n o p q r s t u v w x y z 0 1 2 3 ' for _ in range(20)]!r}\n"
        "def reconstruct(g, device='cpu'):\n"
        "    return {'w': torch.tensor([float(ord(c)) for s in P for c in s], device=device)}\n"
    )
    assert not audit_decoder_source(dec_e11)["passed"]
    assert not audit_decoder_ast(dec_e11).passed

    return {
        "status": "PASS",
        "exact_parity_report": {
            "passed": rep_ok.passed,
            "shared_decoder_code_bits": rep_ok.shared_decoder_code_bits,
            "marginal_genome_total_bits": rep_ok.marginal_genome_total_bits,
            "total_executable_bits": rep_ok.total_executable_bits,
            "reconstruct_ms": rep_ok.compute_ledger["reconstruct_ms"],
            "infer_ms": rep_ok.compute_ledger["infer_ms"],
        },
        "non_conflation_guard_blocked": not rep_bad_conflate.passed,
        "learning_rule_report": {
            "passed": rep_rule.passed,
            "shared_decoder_code_bits": rep_rule.shared_decoder_code_bits,
            "marginal_genome_total_bits": rep_rule.marginal_genome_total_bits,
            "total_executable_bits": rep_rule.total_executable_bits,
            "reconstruct_ms": rep_rule.compute_ledger["reconstruct_ms"],
            "infer_ms": rep_rule.compute_ledger["infer_ms"],
        },
        "e11_dual_ast_blocked": True,
    }


if __name__ == "__main__":
    print(json.dumps(run_p2_accounting_selftest(), indent=2))
