"""Comprehensive unit, forgery-rejection, and zero-float AST tests for Paper 84."""

from __future__ import annotations

import ast
import copy
import json
from pathlib import Path

import pytest

from src.thermo_objectivity_verifier import SCHEMA_VERSION, verify_certificate, verify_directory

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "src" / "thermo_objectivity_verifier.py"


def _load(cid: str) -> dict:
    return json.loads((CERT_DIR / f"{cid}.json").read_text(encoding="utf-8"))


def test_all_16_canonical_certificates_pass() -> None:
    results = verify_directory(CERT_DIR)
    assert len(results) == 16
    assert all(r["status"] == "PASS" for r in results)


@pytest.mark.parametrize("cid", [f"C{i:02d}" for i in range(1, 17)])
def test_individual_certificate_pass(cid: str) -> None:
    res = verify_certificate(_load(cid))
    assert res["cert_id"] == cid
    assert res["status"] == "PASS"


def test_zero_float_ast_audit() -> None:
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            pytest.fail(f"Float literal found in verifier: {node.value}")
        if isinstance(node, ast.Name) and node.id in {"float", "math", "cmath", "decimal", "numpy", "np", "scipy"}:
            pytest.fail(f"Forbidden floating-point identifier found: {node.id}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                if m.split(".")[0] in {"math", "cmath", "decimal", "numpy", "scipy"}:
                    pytest.fail(f"Forbidden import found: {m}")


def test_reject_wrong_schema() -> None:
    c = _load("C01")
    c["schema"] = "WRONG-1.0"
    with pytest.raises(ValueError, match="Unsupported schema"):
        verify_certificate(c)


def test_reject_bool_as_int_coercion() -> None:
    c = _load("C05")
    c["k_access"] = True  # bool is subclass of int in Python; must reject!
    with pytest.raises(ValueError, match="strict integer"):
        verify_certificate(c)


def test_reject_int_as_bool_coercion() -> None:
    c = _load("C05")
    c["can_reduce_objectivity"] = 0
    with pytest.raises(ValueError, match="strict JSON boolean"):
        verify_certificate(c)


def test_forgery_m1_claim_reachable_beyond_critical_angle() -> None:
    c = _load("C04")
    c["reachable"] = True
    c["e1_star"] = [0, 1]
    c["W_opt_misaligned_landauer_bracket"] = [[0, 1], [100, 1]]
    with pytest.raises(ValueError, match="unreachable"):
        verify_certificate(c)


def test_forgery_m1_bad_e1_star() -> None:
    c = _load("C02")
    c["e1_star"] = [1, 10]
    with pytest.raises(ValueError, match="e1_star mismatch"):
        verify_certificate(c)


def test_forgery_m1_tight_wrong_delta_bracket() -> None:
    c = _load("C01")
    c["delta_bracket"] = [[1, 10], [2, 10]]
    with pytest.raises(ValueError, match="delta_bracket"):
        verify_certificate(c)


def test_forgery_m2_claim_reduction_below_access_threshold() -> None:
    c = _load("C05")
    c["can_reduce_objectivity"] = True
    with pytest.raises(ValueError, match="Access threshold violated"):
        verify_certificate(c)


def test_forgery_m2_silent_consolidation_with_erasure() -> None:
    c = _load("C06")
    c["sector_second_law"]["I_f_nats_bracket"] = [[0, 1], [0, 1]]
    with pytest.raises(ValueError, match="I_f_nats_bracket"):
        verify_certificate(c)


def test_forgery_m2_negative_ordinary_entropy_production() -> None:
    c = _load("C07")
    c["sector_second_law"]["Sigma_A_nats"] = [-1, 10]
    with pytest.raises(ValueError, match="Sigma_A must be >= 0"):
        verify_certificate(c)


def test_forgery_m2_k_copies_exceeds_k_access() -> None:
    c = _load("C05")
    c["parity_extraction"]["k_perfect_copies"] = 9  # exceeds k_access = 7!
    with pytest.raises(ValueError, match="k_perfect_copies must satisfy"):
        verify_certificate(c)


def test_forgery_m2_noisy_bsc_wrong_mutual_info() -> None:
    c = _load("C08")
    # Try substituting single-copy mutual info 0.368 instead of true 2-copy 0.514375!
    c["sector_second_law"]["I_i_nats_bracket"] = [[367, 1000], [369, 1000]]
    with pytest.raises(ValueError, match="I_i_nats_bracket"):
        verify_certificate(c)


def test_forgery_m3_claim_sub_bound_speed_limit_admissible() -> None:
    c = _load("C10")
    c["speed_limit"]["admissible"] = True
    with pytest.raises(ValueError, match="Speed limit admissibility mismatch"):
        verify_certificate(c)


def test_forgery_m3_bad_parallel_sequential_ratio() -> None:
    c = _load("C09")
    c["parallel_vs_sequential"]["Sigma_seq_min"] = copy.deepcopy(
        c["parallel_vs_sequential"]["Sigma_par_min"]
    )
    with pytest.raises(ValueError, match="Sigma_seq_min mismatch"):
        verify_certificate(c)


def test_forgery_m4_drift_filter_wrong_outrun() -> None:
    c = _load("C13")
    c["outrun_ratio_bracket"] = [[500, 1], [600, 1]]
    with pytest.raises(ValueError, match="outrun_ratio_bracket"):
        verify_certificate(c)


def test_forgery_m4_bio_resource_boundary_breach_claimed_sustainable() -> None:
    c = _load("C16")
    c["within_resource_boundary"] = True
    with pytest.raises(ValueError, match="exceeds budget"):
        verify_certificate(c)
