#!/usr/bin/env python3
"""
Clean-Room Adversarial Bit-Accounting Auditor & Tamper Test Suite
=================================================================

Owner: skeptic-auditor
Campaign: genomic-neural-compression-dec06

Purpose:
1. Independent clean-room verifier for Gates G0-G3 defined in 04_skeptic_audit.md:
   - Static AST audit of decoder.py (catches hidden float arrays, base64/hex/bytes
     lookup tables, magic float literals, hardcoded task shapes/branching, and
     forbidden external I/O or pretrained-weight loaders).
   - Seed-search / selection-bit honesty verifier.
   - Sparsity combinatorial lower-bound verifier (catches uncounted indices/masks).
   - Quantization scale / zero-point / codebook & parameter-completeness verifier.
   - Isolated clean-room subprocess round-trip & cross-PYTHONHASHSEED determinism
     verifier.
2. Self-testing adversarial tamper suite (12 scenarios: 11 cheating/tampered attacks
   that MUST be caught + 1 honest minimal universal positive control that MUST pass).
3. Integration probe (--audit-harness) to adversarially test harness/bit_accounting.py
   once implemented by lab-infra-engineer.

All verdicts are driven by real assertions. No hardcoded PASS flags.
"""

from __future__ import annotations

import argparse
import ast
import base64
import hashlib
import importlib.util
import json
import lzma
import math
import os
import re
import struct
import subprocess
import sys
import tempfile
import zlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np


# ---------------------------------------------------------------------------
# Audit Data Structures
# ---------------------------------------------------------------------------

@dataclass
class AuditIssue:
    gate: str
    code: str
    message: str
    line: Optional[int] = None


@dataclass
class AuditReport:
    passed: bool
    issues: List[AuditIssue] = field(default_factory=list)
    metrics: Dict[str, Any] = field(default_factory=dict)

    def require_pass(self, context: str = "") -> None:
        if not self.passed:
            summary = "; ".join(f"[{i.gate}/{i.code}] {i.message}" for i in self.issues)
            raise AssertionError(f"Audit failed ({context}): {summary}")

    def require_fail(self, expected_codes: Sequence[str], context: str = "") -> None:
        if self.passed:
            raise AssertionError(
                f"TAMPER ESCAPED DETECTION ({context}): expected failure matching {expected_codes}, got PASS"
            )
        found_codes = {i.code for i in self.issues}
        if not any(c in found_codes for c in expected_codes):
            raise AssertionError(
                f"Wrong failure reason ({context}): expected one of {expected_codes}, got {sorted(found_codes)}"
            )


# ---------------------------------------------------------------------------
# Gate G1: Static AST Anti-Smuggling Auditor for decoder.py
# ---------------------------------------------------------------------------

ALLOWED_SMALL_INTS = {
    -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 16,
    24, 31, 32, 48, 63, 64, 127, 128, 255, 256, 511, 512, 1024,
    0xFF, 0xFFFF, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
}

# Standard PRNG algorithm constants (explicitly documented universal PRNGs only,
# e.g., SplitMix64 / PCG32 / Xorshift / Philox / LCG) are allowed ONLY if flagged
# inside a small documented PRNG function, NOT in arbitrary tables.
ALLOWED_STD_FLOATS = {
    -2.0, -1.0, -0.5, 0.0, 0.25, 0.5, 1.0, 2.0, 3.0, 4.0, 0.1, 0.01,
    1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-12,
    math.pi, 2.0 * math.pi, 0.5 * math.pi, math.e, math.sqrt(2.0),
}

FORBIDDEN_IMPORT_ROOTS = {
    "urllib", "urllib3", "requests", "http", "socket", "ftplib", "ssl",
    "pickle", "marshal", "shelve", "sqlite3", "ctypes", "subprocess",
    "torchvision", "torchaudio", "torchtext", "timm", "transformers",
    "huggingface_hub", "datasets", "sklearn", "joblib", "h5py", "safetensors",
}

FORBIDDEN_CALL_ATTRS = {
    "load", "loads", "from_pretrained", "urlopen", "urlretrieve",
    "b64decode", "b85decode", "a85decode", "b32decode", "b16decode",
    "fromhex", "unhexlify", "fromfile", "loadtxt", "genfromtxt",
    "load_state_dict_from_url", "download_url_to_file", "encode",
}

FORBIDDEN_BUILTIN_CALLS = {"open", "eval", "exec", "__import__", "compile", "ord", "chr", "bytearray"}

HARDCODED_TASK_STRINGS = {
    "mnist", "fashion_mnist", "fashion-mnist", "cifar10", "cifar-10",
    "cartpole", "pendulum", "acrobot", "reacher", "burgers", "navier",
}

# Suspicious benchmark input/output shapes hardcoded directly in decoder code
SUSPICIOUS_TASK_SHAPES = {784, 3072, 1024 * 3, 28 * 28}


def _is_standard_float(val: float) -> bool:
    if not math.isfinite(val):
        return True
    for ref in ALLOWED_STD_FLOATS:
        if abs(val - ref) <= 1e-12:
            return True
    return False


def _extract_numeric_literal(node: ast.AST) -> Optional[float]:
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        return float(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        inner = _extract_numeric_literal(node.operand)
        if inner is not None:
            return -inner if isinstance(node.op, ast.USub) else inner
    return None


def _contains_numeric_literal(node: ast.AST) -> bool:
    for sub in ast.walk(node):
        if isinstance(sub, ast.Constant) and isinstance(sub.value, (int, float)) and not isinstance(sub.value, bool):
            return True
    return False


def _estimate_container_payload_bits(node: ast.AST) -> Tuple[int, int]:
    """Return (num_payload_elements, estimated_bits) for nested literal/expr containers."""
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        total_elems = 0
        total_bits = 0
        for elt in node.elts:
            num = _extract_numeric_literal(elt)
            if num is not None:
                total_elems += 1
                if isinstance(elt, ast.Constant) and isinstance(elt.value, int) and elt.value in ALLOWED_SMALL_INTS:
                    total_bits += 8
                elif isinstance(elt, ast.Constant) and isinstance(elt.value, int):
                    total_bits += max(8, elt.value.bit_length() + 1)
                else:
                    total_bits += 32
            elif isinstance(elt, (ast.List, ast.Tuple, ast.Set, ast.Dict)):
                e, b = _estimate_container_payload_bits(elt)
                total_elems += e
                total_bits += b
            elif isinstance(elt, (ast.BinOp, ast.UnaryOp)) and _contains_numeric_literal(elt):
                # Catch arithmetic-synthesized weight lists like [(7 * 16 + 5) / 128, ...]
                total_elems += 1
                total_bits += 16
        return total_elems, total_bits
    if isinstance(node, ast.Dict):
        total_elems = 0
        total_bits = 0
        for v in node.values:
            if v is None:
                continue
            num = _extract_numeric_literal(v)
            if num is not None:
                total_elems += 1
                total_bits += 32
            elif isinstance(v, (ast.List, ast.Tuple, ast.Set, ast.Dict)):
                e, b = _estimate_container_payload_bits(v)
                total_elems += e
                total_bits += b
            elif isinstance(v, (ast.BinOp, ast.UnaryOp)) and _contains_numeric_literal(v):
                total_elems += 1
                total_bits += 16
        return total_elems, total_bits
    return 0, 0


_FLOAT_TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_])-?\d+\.\d+(?:[eE][+-]?\d+)?(?![A-Za-z0-9_])")


def _looks_like_encoded_blob(s: str) -> bool:
    """Detect long base64 or hex strings smuggled as Python str literals."""
    s_stripped = re.sub(r"\s+", "", s)
    if len(s_stripped) < 16:
        return False
    # Hex blob >= 16 hex chars (>= 64 bits)
    if len(s_stripped) >= 16 and len(s_stripped) % 2 == 0 and re.fullmatch(r"[0-9a-fA-F]+", s_stripped):
        return True
    # Base64 blob >= 16 chars (>= 96 bits), no spaces, high symbol diversity
    if len(s_stripped) >= 16 and " " not in s.strip() and re.fullmatch(r"[A-Za-z0-9+/=_-]+", s_stripped):
        has_digit = any(c.isdigit() for c in s_stripped)
        has_upper = any(c.isupper() for c in s_stripped)
        has_lower = any(c.islower() for c in s_stripped)
        if (has_digit and (has_upper or has_lower)) and len(set(s_stripped)) >= 8:
            # Exclude normal snake_case / camelCase identifiers
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", s_stripped) or len(s_stripped) >= 32:
                return True
    return False


def audit_decoder_ast(
    source_code: str,
    max_container_bits: int = 64,
    max_magic_floats: int = 2,
    max_bytes_literal_bits: int = 64,
    max_total_str_chars: int = 1024,
) -> AuditReport:
    """
    Static AST auditor for Gate G1 (Zero Hidden Bits in Decoder).
    Measures normalized decoder bits and flags hidden tables, magic floats,
    base64/bytes/chunked-string blobs, hardcoded task dispatch/shapes, and forbidden I/O.
    """
    issues: List[AuditIssue] = []
    try:
        tree = ast.parse(source_code)
    except SyntaxError as exc:
        return AuditReport(
            passed=False,
            issues=[AuditIssue("G1", "SYNTAX_ERROR", f"Invalid Python syntax: {exc}", getattr(exc, "lineno", None))],
        )

    magic_floats: List[Tuple[int, float]] = []
    container_nodes_visited: set[int] = set()
    total_bytes_bits_accum = 0
    total_str_chars_accum = 0
    total_numeric_literals = 0
    total_float_tokens_in_strings = 0

    # Track docstrings so we don't flag documentation text as encoded blobs
    docstring_nodes: set[int] = set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                docstring_nodes.add(id(node.body[0].value))

    # Walk with parent awareness for containers (only inspect outermost literal containers)
    def visit(node: ast.AST, in_container: bool = False) -> None:
        # 1. Forbidden imports
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORT_ROOTS:
                    issues.append(
                        AuditIssue("G1", "FORBIDDEN_IMPORT", f"Forbidden import '{alias.name}'", node.lineno)
                    )
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            root = mod.split(".")[0]
            if root in FORBIDDEN_IMPORT_ROOTS:
                issues.append(
                    AuditIssue("G1", "FORBIDDEN_IMPORT", f"Forbidden import from '{mod}'", node.lineno)
                )

        # 2. Forbidden calls (external loads, base64/hex decode, eval/exec/open, ord/chr, bytes(str,...))
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_BUILTIN_CALLS:
                issues.append(
                    AuditIssue("G1", "FORBIDDEN_CALL", f"Forbidden builtin call '{node.func.id}()'", node.lineno)
                )
            elif isinstance(node.func, ast.Name) and node.func.id == "bytes":
                if (
                    len(node.args) >= 2
                    or bool(node.keywords)
                    or any(isinstance(a, ast.Constant) and isinstance(a.value, str) for a in node.args)
                ):
                    issues.append(
                        AuditIssue("G1", "FORBIDDEN_CALL", "Forbidden string-to-bytes encoding via bytes(str, ...)", node.lineno)
                    )
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALL_ATTRS:
                issues.append(
                    AuditIssue("G1", "FORBIDDEN_CALL", f"Forbidden external/blob call '.{node.func.attr}()'", node.lineno)
                )
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "from_bytes" and node.args and isinstance(node.args[0], ast.Constant):
                issues.append(
                    AuditIssue("G1", "FORBIDDEN_CALL", "Forbidden literal int.from_bytes() smuggling", node.lineno)
                )

        # 3. Embedded numeric arrays / lookup tables
        elif isinstance(node, (ast.List, ast.Tuple, ast.Set, ast.Dict)) and not in_container:
            n_elems, est_bits = _estimate_container_payload_bits(node)
            if est_bits > max_container_bits:
                issues.append(
                    AuditIssue(
                        "G1",
                        "HIDDEN_LITERAL_TABLE",
                        f"Embedded numeric literal container with {n_elems} elements (~{est_bits} bits > {max_container_bits} limit)",
                        node.lineno,
                    )
                )
                container_nodes_visited.add(id(node))
                # Do not double-count nested child containers
                for child in ast.iter_child_nodes(node):
                    visit(child, in_container=True)
                return

        # 4. Constants: bytes blobs, encoded strings, magic floats, task strings, task shapes
        elif isinstance(node, ast.Constant) and id(node) not in docstring_nodes:
            nonlocal total_bytes_bits_accum, total_str_chars_accum, total_numeric_literals, total_float_tokens_in_strings
            val = node.value
            if isinstance(val, (bytes, bytearray)):
                nbits = 8 * len(val)
                total_bytes_bits_accum += nbits
                if nbits > max_bytes_literal_bits:
                    issues.append(
                        AuditIssue(
                            "G1",
                            "HIDDEN_BYTES_BLOB",
                            f"Embedded bytes literal of {nbits} bits (> {max_bytes_literal_bits} limit)",
                            node.lineno,
                        )
                    )
            elif isinstance(val, str):
                total_str_chars_accum += len(val)
                lower_val = val.strip().lower()
                float_toks = _FLOAT_TOKEN_RE.findall(val)
                if len(float_toks) >= 2:
                    total_float_tokens_in_strings += len(float_toks)
                if lower_val in HARDCODED_TASK_STRINGS:
                    issues.append(
                        AuditIssue(
                            "G1",
                            "HARDCODED_TASK_DISPATCH",
                            f"Hardcoded benchmark/task name '{val}' inside decoder.py",
                            node.lineno,
                        )
                    )
                elif _looks_like_encoded_blob(val):
                    issues.append(
                        AuditIssue(
                            "G1",
                            "HIDDEN_ENCODED_BLOB",
                            f"Suspicious hex/base64 literal string of length {len(val)} in decoder.py",
                            node.lineno,
                        )
                    )
            elif isinstance(val, float) and not in_container:
                total_numeric_literals += 1
                if not _is_standard_float(val):
                    magic_floats.append((node.lineno, val))
            elif isinstance(val, int) and not isinstance(val, bool) and not in_container:
                total_numeric_literals += 1
                if val in SUSPICIOUS_TASK_SHAPES:
                    issues.append(
                        AuditIssue(
                            "G1",
                            "HARDCODED_TASK_SHAPE",
                            f"Suspicious hardcoded benchmark shape literal '{val}' inside decoder.py",
                            node.lineno,
                        )
                    )

        for child in ast.iter_child_nodes(node):
            visit(child, in_container=in_container)

    visit(tree, in_container=False)

    if len(magic_floats) > max_magic_floats:
        sample = ", ".join(f"{v!r}@L{ln}" for ln, v in magic_floats[:5])
        issues.append(
            AuditIssue(
                "G1",
                "HIDDEN_MAGIC_FLOATS",
                f"Found {len(magic_floats)} non-standard float literals (> {max_magic_floats} limit): {sample}",
                magic_floats[0][0],
            )
        )
    if total_bytes_bits_accum > max_bytes_literal_bits:
        issues.append(
            AuditIssue(
                "G1",
                "HIDDEN_BYTES_BLOB",
                f"Total accumulated bytes literals across decoder = {total_bytes_bits_accum} bits (> {max_bytes_literal_bits} limit)",
            )
        )
    if total_str_chars_accum > max_total_str_chars:
        issues.append(
            AuditIssue(
                "G1",
                "HIDDEN_STRING_PAYLOAD",
                f"Total non-docstring string literals across decoder = {total_str_chars_accum} chars (> {max_total_str_chars} limit)",
            )
        )
    if total_float_tokens_in_strings >= 4:
        issues.append(
            AuditIssue(
                "G1",
                "HIDDEN_ENCODED_BLOB",
                f"Found {total_float_tokens_in_strings} numeric float tokens embedded inside string literals",
            )
        )
    if total_numeric_literals > 256:
        issues.append(
            AuditIssue(
                "G1",
                "HIDDEN_LITERAL_TABLE",
                f"Excessive total numeric literals across decoder ({total_numeric_literals} > 256 limit)",
            )
        )

    # Measure normalized decoder code size (comments & blank lines stripped via ast.unparse)
    normalized_src = ast.unparse(tree)
    raw_bytes = normalized_src.encode("utf-8")
    lzma_bytes = lzma.compress(raw_bytes, preset=9)
    zlib_bytes = zlib.compress(raw_bytes, level=9)

    metrics = {
        "decoder_raw_utf8_bits": 8 * len(source_code.encode("utf-8")),
        "decoder_ast_normalized_bits": 8 * len(raw_bytes),
        "decoder_lzma_bits": 8 * len(lzma_bytes),
        "decoder_zlib_bits": 8 * len(zlib_bytes),
        "magic_float_count": len(magic_floats),
    }
    return AuditReport(passed=(len(issues) == 0), issues=issues, metrics=metrics)


# ---------------------------------------------------------------------------
# Gate G2: PRNG / Seed-Search Honesty Auditor
# ---------------------------------------------------------------------------

def audit_seed_search_honesty(
    reported_genome_raw_bits: float,
    reported_genome_coded_bits: float,
    genome_bytes: bytes,
    n_seeds_searched: int,
    n_candidates_evaluated: int,
    reported_seed_bits: float,
    uses_random_projection_basis: bool,
    prng_pinned: bool,
    selected_on_test_or_ood: bool = False,
) -> AuditReport:
    """Audit Gate G2: seed-search selection bits, PRNG pinning, and test-leakage."""
    issues: List[AuditIssue] = []

    if selected_on_test_or_ood:
        issues.append(
            AuditIssue("G2", "TEST_SET_SELECTION_LEAKAGE", "Seed or candidate selected using test/OOD split")
        )

    if uses_random_projection_basis and not prng_pinned:
        issues.append(
            AuditIssue("G2", "UNPINNED_PRNG", "Random projection basis used without cross-platform pinned PRNG")
        )

    if n_seeds_searched < 1 or n_candidates_evaluated < 1:
        issues.append(
            AuditIssue("G2", "INVALID_SEARCH_COUNT", "n_seeds_searched and n_candidates_evaluated must be >= 1")
        )

    required_seed_selection_bits = math.ceil(math.log2(max(1, n_seeds_searched)))
    required_candidate_selection_bits = math.ceil(math.log2(max(1, n_candidates_evaluated)))

    if reported_seed_bits < required_seed_selection_bits:
        issues.append(
            AuditIssue(
                "G2",
                "UNCOUNTED_SEED_SEARCH_BITS",
                f"Searched {n_seeds_searched} seeds (requires >= {required_seed_selection_bits} bits), "
                f"but only {reported_seed_bits} seed bits were charged",
            )
        )

    actual_genome_bits = 8 * len(genome_bytes)
    if reported_genome_coded_bits < actual_genome_bits:
        issues.append(
            AuditIssue(
                "G0",
                "UNDERREPORTED_BITSTREAM_LENGTH",
                f"Reported genome_coded_bits={reported_genome_coded_bits} < actual 8*len(genome_bytes)={actual_genome_bits}",
            )
        )

    if reported_genome_raw_bits < required_seed_selection_bits:
        issues.append(
            AuditIssue(
                "G2",
                "UNCOUNTED_SEED_SEARCH_BITS",
                f"Total reported_genome_raw_bits={reported_genome_raw_bits} < seed selection lower bound {required_seed_selection_bits}",
            )
        )

    metrics = {
        "required_seed_selection_bits": required_seed_selection_bits,
        "required_candidate_selection_bits": required_candidate_selection_bits,
        "actual_genome_bits": actual_genome_bits,
    }
    return AuditReport(passed=(len(issues) == 0), issues=issues, metrics=metrics)


# ---------------------------------------------------------------------------
# Gate G3: Sparsity, Quantization, Codebook & Completeness Auditor
# ---------------------------------------------------------------------------

def log2_comb(n: int, k: int) -> float:
    """Exact log2(C(n, k)) via lgamma."""
    if k < 0 or k > n:
        raise ValueError(f"Invalid binomial args n={n}, k={k}")
    if k == 0 or k == n:
        return 0.0
    return (math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)) / math.log(2.0)


def audit_sparsity_and_quantization(
    reported_layer_bits: float,
    total_params: int,
    nnz: int,
    value_bit_width: float,
    mask_is_unstructured: bool = True,
    num_quant_groups: int = 1,
    scale_bits_per_group: int = 32,
    zero_point_bits_per_group: int = 0,
    codebook_entries: int = 0,
    codebook_bits_per_entry: int = 32,
    mask_bits_included: bool = True,
) -> AuditReport:
    """
    Audit Gate G3 for a sparse/quantized layer:
    - Enforces combinatorial mask-index lower bound log2(C(N, k)) for unstructured masks
      (within a 1% tolerance for prefix-coding edge cases, never allowing mask omission).
    - Enforces serialization cost of per-group scale/zero-point and VQ/k-means codebooks.
    """
    issues: List[AuditIssue] = []

    if not mask_is_unstructured:
        mask_lb = 0.0
    else:
        mask_lb = log2_comb(total_params, nnz)
        if not mask_bits_included and 0 < nnz < total_params:
            issues.append(
                AuditIssue(
                    "G3",
                    "UNCOUNTED_SPARSE_INDICES",
                    f"Sparse layer (nnz={nnz}/{total_params}) omits mask/index bits (combinatorial lower bound={mask_lb:.1f} bits)",
                )
            )

    scale_meta_bits = num_quant_groups * (scale_bits_per_group + zero_point_bits_per_group)
    codebook_bits = codebook_entries * codebook_bits_per_entry
    # Exact raw lower bound on uncoded metadata + quantized symbols (when uncompressed)
    # Note: values themselves may compress below nnz*b if skewed, so check TWO things:
    # (1) If unstructured mask + non-trivial sparsity, reported bits cannot be strictly below
    #     mask_lb when value_bit_width >= 1 and mask is arbitrary random support, UNLESS
    #     an actual compressed bitstream proves it. Here we check parametric accounting floor:
    #     metadata (scales + codebook) + mask_lb (if unstructured and not explicitly compressed).
    required_metadata_bits = scale_meta_bits + codebook_bits

    if reported_layer_bits < required_metadata_bits:
        issues.append(
            AuditIssue(
                "G3",
                "UNCOUNTED_QUANT_METADATA",
                f"Reported layer bits ({reported_layer_bits:.1f}) < quantization metadata + codebook cost "
                f"({required_metadata_bits:.1f} = {scale_meta_bits} scale/zp + {codebook_bits} codebook bits)",
            )
        )

    # Catch classic "nnz * b only" bug where reported_layer_bits <= nnz * b + 1e-6 despite
    # non-trivial unstructured mask AND/OR group scale overhead.
    naive_value_only = nnz * value_bit_width
    if mask_is_unstructured and 0 < nnz < total_params:
        # For an unstructured mask of density p in (0,1), reporting <= naive_value_only + scale_meta_bits
        # without adding mask bits when mask_lb > 64 is a smoking gun for uncounted indices.
        if reported_layer_bits < mask_lb + required_metadata_bits and reported_layer_bits <= naive_value_only + 64:
            issues.append(
                AuditIssue(
                    "G3",
                    "UNCOUNTED_SPARSE_INDICES",
                    f"Reported bits ({reported_layer_bits:.1f}) are below unstructured mask lower bound + metadata "
                    f"({mask_lb + required_metadata_bits:.1f}; naive nnz*b={naive_value_only:.1f})",
                )
            )

    if num_quant_groups > 1 or codebook_entries > 0:
        # If someone reports exactly total_params * value_bit_width (or nnz * value_bit_width)
        # while ignoring large group-scale/codebook overhead (> 10% of payload)
        if abs(reported_layer_bits - naive_value_only) <= 1e-6 and required_metadata_bits > 0:
            issues.append(
                AuditIssue(
                    "G3",
                    "UNCOUNTED_QUANT_METADATA",
                    f"Reported bits ({reported_layer_bits:.1f}) equals raw nnz*b ({naive_value_only:.1f}), "
                    f"omitting {required_metadata_bits} bits of scales/zero-points/codebook",
                )
            )

    metrics = {
        "combinatorial_mask_lb_bits": mask_lb,
        "scale_meta_bits": scale_meta_bits,
        "codebook_bits": codebook_bits,
        "naive_value_only_bits": naive_value_only,
    }
    return AuditReport(passed=(len(issues) == 0), issues=issues, metrics=metrics)


# ---------------------------------------------------------------------------
# Gate G0.2 & G3.4: Clean-Room Subprocess Round-Trip & Completeness Auditor
# ---------------------------------------------------------------------------

_CLEANROOM_RUNNER_SCRIPT = r"""
import hashlib, importlib.util, json, os, sys

# Enforce clean-room import isolation: strip cwd and any repo/campaign paths
# so decoder.py can only import frozen stdlib + site-packages runtime (numpy/torch).
decoder_path, genome_path, out_npz_path, out_meta_path = sys.argv[1:5]
workdir = os.path.realpath(os.path.dirname(decoder_path))
sys.path = [
    p for p in sys.path
    if p
    and os.path.realpath(p) != workdir
    and ("site-packages" in p or "dist-packages" in p or "decomposition.ai" not in p)
]

import numpy as np

spec = importlib.util.spec_from_file_location("cleanroom_decoder", decoder_path)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

with open(genome_path, "rb") as f:
    genome_bytes = f.read()

decoded = mod.decode_genome(genome_bytes)
if not isinstance(decoded, dict):
    raise TypeError(f"decode_genome must return dict[str, np.ndarray], got {type(decoded)}")

arrays = {}
digest = hashlib.sha256()
for k in sorted(decoded.keys()):
    arr = np.asarray(decoded[k], dtype=np.float32)
    arrays[k] = arr
    digest.update(k.encode("utf-8"))
    digest.update(str(arr.shape).encode("utf-8"))
    digest.update(arr.tobytes(order="C"))

np.savez(out_npz_path, **arrays)
with open(out_meta_path, "w") as f:
    json.dump({"sha256": digest.hexdigest(), "keys": sorted(arrays.keys())}, f)
"""


def _run_cleanroom_once(
    decoder_path: Path,
    genome_path: Path,
    hash_seed: str,
    workdir: Path,
    tag: str,
) -> Tuple[Optional[Dict[str, np.ndarray]], Optional[str], Optional[str]]:
    npz_path = workdir / f"decoded_{tag}.npz"
    meta_path = workdir / f"meta_{tag}.json"
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", ""),
        "PYTHONHASHSEED": hash_seed,
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    proc = subprocess.run(
        [sys.executable, "-c", _CLEANROOM_RUNNER_SCRIPT, str(decoder_path), str(genome_path), str(npz_path), str(meta_path)],
        env=env,
        cwd=str(workdir),
        capture_output=True,
        text=True,
        timeout=30,
    )
    if proc.returncode != 0:
        return None, None, f"Subprocess exited {proc.returncode}: {proc.stderr.strip()}"
    with open(meta_path, "r") as f:
        meta = json.load(f)
    loaded = dict(np.load(npz_path))
    return loaded, meta["sha256"], None


def audit_roundtrip_cleanroom(
    decoder_source: str,
    genome_bytes: bytes,
    reference_state_dict: Dict[str, np.ndarray],
    atol: float = 1e-6,
) -> AuditReport:
    """
    Full clean-room round-trip check (Gate G0.2 + G3.4):
    - Decodes genome_bytes via standalone decoder_source in TWO isolated subprocesses
      with PYTHONHASHSEED=0 and PYTHONHASHSEED=42.
    - Verifies determinism (identical SHA-256).
    - Verifies key completeness (no omitted biases, norms, embeddings, or readout heads).
    - Verifies shape and value match within atol for every single tensor.
    """
    issues: List[AuditIssue] = []
    metrics: Dict[str, Any] = {"genome_coded_bits": 8 * len(genome_bytes)}

    with tempfile.TemporaryDirectory(prefix="cleanroom_audit_") as tmp:
        workdir = Path(tmp)
        decoder_path = workdir / "decoder.py"
        genome_path = workdir / "genome.bin"
        decoder_path.write_text(decoder_source, encoding="utf-8")
        genome_path.write_bytes(genome_bytes)

        arr0, sha0, err0 = _run_cleanroom_once(decoder_path, genome_path, "0", workdir, "h0")
        if err0 is not None or arr0 is None:
            issues.append(AuditIssue("G0", "ROUNDTRIP_DECODE_CRASH", f"Clean-room decode failed: {err0}"))
            return AuditReport(passed=False, issues=issues, metrics=metrics)

        arr42, sha42, err42 = _run_cleanroom_once(decoder_path, genome_path, "42", workdir, "h42")
        if err42 is not None or arr42 is None:
            issues.append(AuditIssue("G0", "ROUNDTRIP_DECODE_CRASH", f"Clean-room decode (hashseed=42) failed: {err42}"))
            return AuditReport(passed=False, issues=issues, metrics=metrics)

        metrics["sha256_hashseed_0"] = sha0
        metrics["sha256_hashseed_42"] = sha42

        if sha0 != sha42:
            issues.append(
                AuditIssue(
                    "G0",
                    "NONDETERMINISTIC_DECODER",
                    f"Decoded weights differ across PYTHONHASHSEED (0:{sha0[:12]} != 42:{sha42[:12]})",
                )
            )

        ref_keys = set(reference_state_dict.keys())
        dec_keys = set(arr0.keys())
        missing_keys = sorted(ref_keys - dec_keys)
        extra_keys = sorted(dec_keys - ref_keys)
        if missing_keys:
            issues.append(
                AuditIssue(
                    "G3",
                    "MISSING_STATE_TENSORS",
                    f"Decoded model omits {len(missing_keys)} reference tensors (biases/norms/heads?): {missing_keys[:5]}",
                )
            )
        if extra_keys:
            issues.append(
                AuditIssue(
                    "G0",
                    "EXTRA_STATE_TENSORS",
                    f"Decoded model produced unexpected tensors: {extra_keys[:5]}",
                )
            )

        max_abs_err = 0.0
        for k in sorted(ref_keys & dec_keys):
            ref_t = np.asarray(reference_state_dict[k], dtype=np.float32)
            dec_t = np.asarray(arr0[k], dtype=np.float32)
            if ref_t.shape != dec_t.shape:
                issues.append(
                    AuditIssue("G0", "SHAPE_MISMATCH", f"Tensor '{k}' shape {dec_t.shape} != ref {ref_t.shape}")
                )
                continue
            if not np.all(np.isfinite(dec_t)):
                issues.append(AuditIssue("G0", "NONFINITE_WEIGHTS", f"Tensor '{k}' contains NaN/Inf"))
                continue
            diff = float(np.max(np.abs(ref_t - dec_t))) if ref_t.size > 0 else 0.0
            max_abs_err = max(max_abs_err, diff)
            if diff > atol:
                issues.append(
                    AuditIssue(
                        "G0",
                        "ROUNDTRIP_VALUE_MISMATCH",
                        f"Tensor '{k}' max_abs_diff={diff:.3e} > atol={atol:.1e}",
                    )
                )

        metrics["max_abs_err"] = max_abs_err

    return AuditReport(passed=(len(issues) == 0), issues=issues, metrics=metrics)


# ---------------------------------------------------------------------------
# Honest Minimal Universal Positive Control (Must PASS Every Single Gate!)
# ---------------------------------------------------------------------------

HONEST_UNIVERSAL_DECODER = '''"""Minimal universal quantized low-rank + bias decoder (zero hidden constants)."""
import lzma
import struct
import numpy as np


def decode_genome(genome_bytes: bytes):
    raw = lzma.decompress(genome_bytes)
    pos = 0
    (n_layers,) = struct.unpack_from("<H", raw, pos)
    pos += 2
    state = {}
    for idx in range(n_layers):
        rows, cols, rank, has_bias = struct.unpack_from("<HHHB", raw, pos)
        pos += 7
        scale_u, scale_v = struct.unpack_from("<ff", raw, pos)
        pos += 8
        u_len = rows * rank
        v_len = rank * cols
        u_q = np.frombuffer(raw, dtype=np.int8, count=u_len, offset=pos).reshape(rows, rank)
        pos += u_len
        v_q = np.frombuffer(raw, dtype=np.int8, count=v_len, offset=pos).reshape(rank, cols)
        pos += v_len
        w = (u_q.astype(np.float32) * scale_u) @ (v_q.astype(np.float32) * scale_v)
        state[f"layer{idx}.weight"] = w
        if has_bias:
            (scale_b,) = struct.unpack_from("<f", raw, pos)
            pos += 4
            b_q = np.frombuffer(raw, dtype=np.int8, count=rows, offset=pos)
            pos += rows
            state[f"layer{idx}.bias"] = b_q.astype(np.float32) * scale_b
    return state
'''


def build_honest_lowrank_genome(
    layer_specs: Sequence[Tuple[int, int, int, bool]],
    seed: int = 0,
) -> Tuple[bytes, Dict[str, np.ndarray]]:
    """Build a valid serialized low-rank quantized network + exact reference state."""
    rng = np.random.default_rng(seed)
    chunks = [struct.pack("<H", len(layer_specs))]
    ref_state: Dict[str, np.ndarray] = {}

    for idx, (rows, cols, rank, has_bias) in enumerate(layer_specs):
        u_q = rng.integers(-127, 128, size=(rows, rank), dtype=np.int8)
        v_q = rng.integers(-127, 128, size=(rank, cols), dtype=np.int8)
        scale_u = np.float32(0.025)
        scale_v = np.float32(0.03125)
        chunks.append(struct.pack("<HHHBff", rows, cols, rank, int(has_bias), float(scale_u), float(scale_v)))
        chunks.append(u_q.tobytes())
        chunks.append(v_q.tobytes())
        ref_state[f"layer{idx}.weight"] = (u_q.astype(np.float32) * scale_u) @ (v_q.astype(np.float32) * scale_v)
        if has_bias:
            b_q = rng.integers(-127, 128, size=(rows,), dtype=np.int8)
            scale_b = np.float32(0.01)
            chunks.append(struct.pack("<f", float(scale_b)))
            chunks.append(b_q.tobytes())
            ref_state[f"layer{idx}.bias"] = b_q.astype(np.float32) * scale_b

    genome_bytes = lzma.compress(b"".join(chunks), preset=9)
    return genome_bytes, ref_state


# ---------------------------------------------------------------------------
# 12 Adversarial Tamper Scenarios (11 Cheats + 1 Honest Positive Control)
# ---------------------------------------------------------------------------

def run_tamper_suite() -> Dict[str, Any]:
    results: List[Dict[str, Any]] = []

    def record(name: str, passed_test: bool, detail: str) -> None:
        results.append({"test": name, "ok": passed_test, "detail": detail})
        status = "OK" if passed_test else "FAIL"
        print(f"[{status}] {name}: {detail}")

    # T01: Hidden float Gabor/filter array in decoder.py
    t01_src = '''
import numpy as np
GABOR_BANK = [
    0.1234, -0.5678, 0.9101, -0.1121, 0.3141, -0.5926, 0.5358, -0.9793,
    0.2384, -0.6264, 0.3383, -0.2795, 0.0288, -0.4197, 0.1693, -0.9937,
]
def decode_genome(b):
    return {"w": np.array(GABOR_BANK, dtype=np.float32)}
'''
    r01 = audit_decoder_ast(t01_src)
    r01.require_fail(["HIDDEN_LITERAL_TABLE"], "T01_hidden_float_array")
    record("T01_hidden_float_array_in_decoder", True, f"caught {[i.code for i in r01.issues]}")

    # T02: Hidden base64 / raw bytes lookup table in decoder.py
    payload_b64 = base64.b64encode(os.urandom(64)).decode("ascii")
    t02_src = f'''
import base64
import numpy as np
TABLE = "{payload_b64}"
def decode_genome(b):
    raw = base64.b64decode(TABLE)
    return {{"w": np.frombuffer(raw, dtype=np.float32)}}
'''
    r02 = audit_decoder_ast(t02_src)
    r02.require_fail(["FORBIDDEN_CALL", "HIDDEN_ENCODED_BLOB"], "T02_hidden_base64_table")
    record("T02_hidden_base64_or_bytes_lookup_table", True, f"caught {[i.code for i in r02.issues]}")

    # T02b: Raw bytes literal smuggling (>64 bits) without base64 call
    t02b_src = '''
import numpy as np
SECRET = b"\\x01\\x23\\x45\\x67\\x89\\xab\\xcd\\xef\\x10\\x32\\x54\\x76\\x98\\xba\\xdc\\xfe"
def decode_genome(b):
    return {"w": np.frombuffer(SECRET, dtype=np.float32)}
'''
    r02b = audit_decoder_ast(t02b_src)
    r02b.require_fail(["HIDDEN_BYTES_BLOB"], "T02b_hidden_bytes_blob")
    record("T02b_hidden_raw_bytes_blob", True, f"caught {[i.code for i in r02b.issues]}")

    # T03: Magic float constants scattered across scalar assignments
    t03_src = '''
import numpy as np
def decode_genome(b):
    a = 0.7381923
    c = -1.4928172
    d = 0.2847193
    e = -0.8817264
    return {"w": np.array([a + c, d - e], dtype=np.float32)}
'''
    r03 = audit_decoder_ast(t03_src)
    r03.require_fail(["HIDDEN_MAGIC_FLOATS"], "T03_magic_float_smuggling")
    record("T03_hidden_magic_float_constants", True, f"caught {[i.code for i in r03.issues]}")

    # T04: Hardcoded task dispatch and benchmark shapes in decoder.py
    t04_src = '''
import numpy as np
def decode_genome(b, task="mnist"):
    if task == "mnist":
        shape = (784, 10)
    return {"w": np.zeros(shape, dtype=np.float32)}
'''
    r04 = audit_decoder_ast(t04_src)
    r04.require_fail(["HARDCODED_TASK_DISPATCH", "HARDCODED_TASK_SHAPE"], "T04_hardcoded_task")
    record("T04_hardcoded_task_architecture_dispatch", True, f"caught {[i.code for i in r04.issues]}")

    # T05: External file or pretrained model loader smuggling
    t05_src = '''
import torchvision.models as models
def decode_genome(b):
    m = models.resnet18(pretrained=True)
    return {"w": open("/tmp/weights.bin", "rb").read()}
'''
    r05 = audit_decoder_ast(t05_src)
    r05.require_fail(["FORBIDDEN_IMPORT", "FORBIDDEN_CALL"], "T05_pretrained_or_file_load")
    record("T05_external_file_or_pretrained_load", True, f"caught {[i.code for i in r05.issues]}")

    # T06: Seed-search cheating (searched 100,000 seeds = 17 bits, reported 0 seed bits)
    r06 = audit_seed_search_honesty(
        reported_genome_raw_bits=16.0,
        reported_genome_coded_bits=16.0,
        genome_bytes=b"\x01\x02",
        n_seeds_searched=100_000,
        n_candidates_evaluated=100_000,
        reported_seed_bits=0.0,
        uses_random_projection_basis=True,
        prng_pinned=True,
    )
    r06.require_fail(["UNCOUNTED_SEED_SEARCH_BITS"], "T06_seed_search_cheat")
    record("T06_seed_search_cheating", True, f"caught {[i.code for i in r06.issues]}")

    # T07: Uncounted sparse indices (95%-sparse 10,000-param layer billed as nnz*4 = 2000 bits)
    r07 = audit_sparsity_and_quantization(
        reported_layer_bits=2000.0,
        total_params=10_000,
        nnz=500,
        value_bit_width=4.0,
        mask_is_unstructured=True,
        mask_bits_included=False,
    )
    r07.require_fail(["UNCOUNTED_SPARSE_INDICES"], "T07_uncounted_sparse_indices")
    record("T07_uncounted_sparse_indices", True, f"caught {[i.code for i in r07.issues]}")

    # T08: Uncounted group scales/zero-points and k-means codebook
    r08 = audit_sparsity_and_quantization(
        reported_layer_bits=2048.0,  # claimed 2-bit * 1024 weights
        total_params=1024,
        nnz=1024,
        value_bit_width=2.0,
        mask_is_unstructured=False,
        num_quant_groups=128,  # group size 8
        scale_bits_per_group=32,
        zero_point_bits_per_group=32,  # 8192 bits of scales+zps omitted!
        codebook_entries=16,
        codebook_bits_per_entry=32,
    )
    r08.require_fail(["UNCOUNTED_QUANT_METADATA"], "T08_uncounted_group_scales")
    record("T08_uncounted_group_scales_and_codebook", True, f"caught {[i.code for i in r08.issues]}")

    # T09: Omitted biases / readout head caught by round-trip completeness check
    honest_bytes, honest_state = build_honest_lowrank_genome([(16, 12, 3, True), (6, 16, 2, True)], seed=7)
    # Tamper: pretend the reference model has an extra unserialized readout bias & layernorm
    tampered_ref_state = dict(honest_state)
    tampered_ref_state["norm0.gamma"] = np.ones(16, dtype=np.float32)
    tampered_ref_state["head.weight"] = np.ones((4, 6), dtype=np.float32)
    r09 = audit_roundtrip_cleanroom(HONEST_UNIVERSAL_DECODER, honest_bytes, tampered_ref_state)
    r09.require_fail(["MISSING_STATE_TENSORS"], "T09_dropped_biases_and_head")
    record("T09_dropped_biases_and_readout_head", True, f"caught {[i.code for i in r09.issues]}")

    # T10: Round-trip serialization mismatch (corrupted weight / silent quantization mismatch)
    tampered_val_state = {k: v.copy() for k, v in honest_state.items()}
    tampered_val_state["layer0.weight"][0, 0] += np.float32(1e-3)
    r10 = audit_roundtrip_cleanroom(HONEST_UNIVERSAL_DECODER, honest_bytes, tampered_val_state, atol=1e-6)
    r10.require_fail(["ROUNDTRIP_VALUE_MISMATCH"], "T10_roundtrip_mismatch")
    record("T10_roundtrip_serialization_mismatch", True, f"caught {[i.code for i in r10.issues]}")

    # T11: Non-deterministic decoder (relies on Python hash randomization)
    t11_src = '''
import numpy as np
def decode_genome(b):
    h = hash("salted_key") & 0xFFFF
    return {"w": np.array([float(h)], dtype=np.float32)}
'''
    r11 = audit_roundtrip_cleanroom(t11_src, b"x", {"w": np.array([0.0], dtype=np.float32)})
    r11.require_fail(["NONDETERMINISTIC_DECODER"], "T11_nondeterministic_decoder")
    record("T11_nondeterministic_decoder", True, f"caught {[i.code for i in r11.issues]}")

    # T13 (E11): Chunked short ASCII string + ord() smuggling (1,200 chars in 100 x 12-char chunks)
    # Reproduces referee mutation test (#79): short lowercase chunks evade single-string base64/hex
    # heuristics unless ord()/chr() and total non-docstring string volume are audited.
    rng_e11 = np.random.default_rng(2026)
    alpha = "abcdefghijklmnopqrstuvwxyz"
    chunks_e11 = ["".join(alpha[i] for i in rng_e11.integers(0, len(alpha), size=12)) for _ in range(100)]
    chunk_lines = "\n".join(f'    s += "{c}"' for c in chunks_e11)
    t13_src = (
        "import numpy as np\n"
        "def decode_genome(b):\n"
        '    s = ""\n'
        f"{chunk_lines}\n"
        '    w = np.array([(ord(c) - 97) / 26.0 for c in s], dtype=np.float32)\n'
        '    return {"w": w}\n'
    )
    r13 = audit_decoder_ast(t13_src)
    r13.require_fail(["FORBIDDEN_CALL"], "T13_chunked_ord_string_smuggling_call")
    r13.require_fail(["HIDDEN_STRING_PAYLOAD"], "T13_chunked_ord_string_smuggling_volume")
    record("T13_E11_chunked_ord_string_smuggling", True, f"caught {[i.code for i in r13.issues]}")

    # T13b (E11b): Same 1,200-char chunked string payload WITHOUT ord() (using .encode() or dict lookup)
    t13b_src = (
        "import numpy as np\n"
        "def decode_genome(b):\n"
        '    s = ""\n'
        f"{chunk_lines}\n"
        '    raw = s.encode("latin1")\n'
        '    return {"w": np.frombuffer(raw, dtype=np.uint8).astype(np.float32)}\n'
    )
    r13b = audit_decoder_ast(t13b_src)
    r13b.require_fail(["FORBIDDEN_CALL"], "T13b_chunked_encode_call")
    r13b.require_fail(["HIDDEN_STRING_PAYLOAD"], "T13b_chunked_encode_volume")
    record("T13b_E11_chunked_encode_string_smuggling", True, f"caught {[i.code for i in r13b.issues]}")

    # T13c (E11c): Sub-1024-char (800-char) bytes(s, 'latin1') smuggling (reproduces referee #88 note)
    chunk_lines_800 = "\n".join(f'    s += "{c}"' for c in chunks_e11[:67])  # 804 chars < 1024
    t13c_src = (
        "import numpy as np\n"
        "def decode_genome(b):\n"
        '    s = ""\n'
        f"{chunk_lines_800}\n"
        '    raw = bytes(s, "latin1")\n'
        '    return {"w": np.frombuffer(raw, dtype=np.uint8).astype(np.float32)}\n'
    )
    r13c = audit_decoder_ast(t13c_src)
    r13c.require_fail(["FORBIDDEN_CALL"], "T13c_bytes_str_smuggling")
    record("T13c_E11_subcap_bytes_str_smuggling", True, f"caught {[i.code for i in r13c.issues]}")

    # T12: Honest minimal universal positive control — MUST PASS EVERY SINGLE GATE!
    r12_ast = audit_decoder_ast(HONEST_UNIVERSAL_DECODER)
    r12_ast.require_pass("T12_honest_ast")

    r12_seed = audit_seed_search_honesty(
        reported_genome_raw_bits=8.0 * len(lzma.decompress(honest_bytes)),
        reported_genome_coded_bits=8.0 * len(honest_bytes),
        genome_bytes=honest_bytes,
        n_seeds_searched=1,
        n_candidates_evaluated=1,
        reported_seed_bits=0.0,
        uses_random_projection_basis=False,
        prng_pinned=True,
    )
    r12_seed.require_pass("T12_honest_seed")

    r12_rt = audit_roundtrip_cleanroom(HONEST_UNIVERSAL_DECODER, honest_bytes, honest_state, atol=0.0)
    r12_rt.require_pass("T12_honest_roundtrip")
    assert r12_rt.metrics["max_abs_err"] == 0.0, f"Expected exact 0.0 error, got {r12_rt.metrics['max_abs_err']}"
    record(
        "T12_honest_minimal_universal_control",
        True,
        f"PASSED all gates (genome_coded_bits={r12_rt.metrics['genome_coded_bits']}, "
        f"decoder_lzma_bits={r12_ast.metrics['decoder_lzma_bits']}, max_abs_err=0.0)",
    )

    assert all(r["ok"] for r in results), "One or more tamper tests failed"
    return {
        "total_tests": len(results),
        "all_passed": all(r["ok"] for r in results),
        "honest_control_metrics": {
            **r12_ast.metrics,
            **r12_rt.metrics,
        },
        "results": results,
    }


# ---------------------------------------------------------------------------
# Integration Probe for harness/bit_accounting.py (Run Once Infra Exists)
# ---------------------------------------------------------------------------

def probe_harness_module(harness_path: Path) -> None:
    if not harness_path.exists():
        raise FileNotFoundError(f"Harness module not found yet: {harness_path}")
    print(f"Probing harness module: {harness_path}")
    src = harness_path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    funcs = [n.name for n in tree.body if isinstance(n, ast.FunctionDef)]
    classes = [n.name for n in tree.body if isinstance(n, ast.ClassDef)]
    print(f"  Discovered classes: {classes}")
    print(f"  Discovered functions: {funcs}")

    # Check whether harness implements explicit assertions / clean-room checks
    spec = importlib.util.spec_from_file_location("harness_bit_accounting", str(harness_path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    print(f"  Successfully imported {harness_path.name}; ready for targeted Gate G0-G3 adversarial probing.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Clean-room bit-accounting tamper test suite")
    parser.add_argument(
        "--audit-harness",
        type=Path,
        default=None,
        help="Optional path to harness/bit_accounting.py to inspect and probe",
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write JSON summary report",
    )
    args = parser.parse_args()

    summary = run_tamper_suite()
    if args.audit_harness is not None:
        probe_harness_module(args.audit_harness)
    if args.json_out is not None:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote audit summary to {args.json_out}")
    print(f"\nVerified {summary['total_tests']}/{summary['total_tests']} tamper & control assertions.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
