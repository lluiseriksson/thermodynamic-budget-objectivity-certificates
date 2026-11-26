"""
Zero-float exact-rational verifier for THERMO-OBJECTIVITY-CERT-1.0
(Paper 84: The Thermodynamic Budget of Objectivity, Wonyong Chung, arXiv:2611.34909v1,
and its Resource-Boundary synthesis).

All arithmetic uses Python arbitrary-precision `int` and `fractions.Fraction`.
Transcendental quantities (ln, log2, H_2, (f/2)coth(f/2)) are rigorously bracketed
by exact rational series with certified remainder bounds — zero floating-point operations.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

SCHEMA_VERSION = "THERMO-OBJECTIVITY-CERT-1.0"

# Exact SI-2019 defining constants (rational)
# c = 299792458 m/s
# h = 6.62607015e-34 J*s = 662607015 / 10^42 J*s
# k_B = 1.380649e-23 J/K = 1380649 / 10^29 J/K
# e = 1.602176634e-19 C = 1602176634 / 10^28 C
SI_C_M_PER_S = Fraction(299792458, 1)
SI_H_J_S = Fraction(662607015, 10**42)
SI_KB_J_PER_K = Fraction(1380649, 10**29)
SI_E_C = Fraction(1602176634, 10**28)
SI_KB_OVER_E_MEV_PER_K = Fraction(138064900, 1602176634)  # exact meV/K
SI_H_OVER_KB_K_PER_GHZ = (SI_H_J_S * Fraction(10**9, 1)) / SI_KB_J_PER_K  # exact K/GHz


def _req_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{name} must be a strict JSON boolean, got {type(val).__name__}")
    return val


def _req_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be a strict integer, got {type(val).__name__}")
    return val


def _req_frac(val: Any, name: str) -> Fraction:
    if isinstance(val, list) and len(val) == 2:
        p = _req_int(val[0], f"{name}[0]")
        q = _req_int(val[1], f"{name}[1]")
        if q <= 0:
            raise ValueError(f"{name} denominator must be > 0")
        return Fraction(p, q)
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val, 1)
    raise ValueError(f"{name} must be [p, q] rational or int, got {val!r}")


def _ln_bracket_ratio(x: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    """
    Certified rational bracket [lo, hi] for ln(x) for any exact rational x > 0.
    Uses reduction x = 2^k * r with r in [2/3, 4/3] and the exact positive-term series:
        ln(r) = 2 * sum_{m=0}^{inf} u^{2m+1} / (2m+1),   u = (r - 1) / (r + 1), |u| <= 1/5.
    For u >= 0, partial sum is a lower bound and adding 2 * u^{2T+1} / ((2T+1)(1 - u^2))
    gives an exact upper bound. For u < 0, signs flip symmetrically.
    """
    if not isinstance(x, Fraction):
        raise TypeError(f"_ln_bracket_ratio requires Fraction, got {type(x).__name__}")
    if x <= 0:
        raise ValueError("ln argument must be strictly positive")

    def _ln_unit(r: Fraction) -> tuple[Fraction, Fraction]:
        u = (r - 1) / (r + 1)
        u2 = u * u
        if u == 0:
            return Fraction(0, 1), Fraction(0, 1)
        s = Fraction(0, 1)
        upow = u
        for m in range(terms):
            s += upow / Fraction(2 * m + 1, 1)
            upow *= u2
        # Remainder bound: |R| <= |u|^{2*terms+1} / ((2*terms+1) * (1 - u^2))
        rem = abs(upow) / (Fraction(2 * terms + 1, 1) * (1 - u2))
        if u > 0:
            return 2 * s, 2 * (s + rem)
        return 2 * (s - rem), 2 * s

    # Reduce x by powers of 2 into [2/3, 4/3]
    k = 0
    r = x
    while r > Fraction(4, 3):
        r /= 2
        k += 1
    while r < Fraction(2, 3):
        r *= 2
        k -= 1
    r_lo, r_hi = _ln_unit(r)
    if k == 0:
        return r_lo, r_hi
    # ln(2) = 2 * ln(4/3) + ln(9/8)? Even simpler: ln(2) = _ln_unit(Fraction(2, 1)) has u=1/3 <= 1/3
    # Better: 2 = (4/3)^2 * (9/8), where u(4/3)=1/7 and u(9/8)=1/17 (super-fast convergence!)
    a_lo, a_hi = _ln_unit(Fraction(4, 3))
    b_lo, b_hi = _ln_unit(Fraction(9, 8))
    ln2_lo = 2 * a_lo + b_lo
    ln2_hi = 2 * a_hi + b_hi
    if k > 0:
        return r_lo + k * ln2_lo, r_hi + k * ln2_hi
    return r_lo + k * ln2_hi, r_hi + k * ln2_lo


def ln2_bracket(terms: int = 30) -> tuple[Fraction, Fraction]:
    return _ln_bracket_ratio(Fraction(2, 1), terms=terms)


def log2_bracket(x: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    if x <= 0:
        raise ValueError("log2 argument must be > 0")
    lx_lo, lx_hi = _ln_bracket_ratio(x, terms=terms)
    l2_lo, l2_hi = ln2_bracket(terms=terms)
    if lx_lo >= 0:
        return lx_lo / l2_hi, lx_hi / l2_lo
    if lx_hi <= 0:
        return lx_lo / l2_lo, lx_hi / l2_hi
    return lx_lo / l2_lo, lx_hi / l2_lo


def binary_entropy_bracket(p: Fraction, terms: int = 30) -> tuple[Fraction, Fraction]:
    """Exact certified rational bracket [lo, hi] for H_2(p) in bits, p in [0, 1]."""
    if p < 0 or p > 1:
        raise ValueError("p must be in [0, 1]")
    if p == 0 or p == 1:
        return Fraction(0, 1), Fraction(0, 1)
    q = 1 - p
    # H_2(p) = p * log2(1/p) + q * log2(1/q)
    a_lo, a_hi = log2_bracket(Fraction(1, 1) / p, terms=terms)
    b_lo, b_hi = log2_bracket(Fraction(1, 1) / q, terms=terms)
    return p * a_lo + q * b_lo, p * a_hi + q * b_hi


def coth_half_factor_bracket(f: Fraction, terms: int = 24) -> tuple[Fraction, Fraction]:
    """
    Certified rational bracket for (f/2) * coth(f/2) = (f/2) * (e^f + 1) / (e^f - 1) for f > 0.
    Uses exact rational Taylor bracket for e^f = sum_{n=0}^{N} f^n/n! with Lagrange remainder.
    """
    if not isinstance(f, Fraction):
        raise TypeError(f"coth_half_factor_bracket requires Fraction, got {type(f).__name__}")
    if f <= 0:
        raise ValueError("affinity f must be > 0")
    # Scale f -> f / 2^m so that y = f / 2^m <= 1/2
    m = 0
    y = f
    while y > Fraction(1, 2):
        y /= 2
        m += 1
    # e^y = sum_{k=0}^N y^k/k! + R_N, 0 < R_N < 2 * y^{N+1}/(N+1)! (since e^{1/2} < 2)
    s = Fraction(0, 1)
    term = Fraction(1, 1)
    for k in range(terms):
        s += term
        term = term * y / Fraction(k + 1, 1)
    ey_lo = s
    ey_hi = s + 2 * term
    # Square m times to get exact bracket for e^f
    ef_lo, ef_hi = ey_lo, ey_hi
    for _ in range(m):
        ef_lo = ef_lo * ef_lo
        ef_hi = ef_hi * ef_hi
    if ef_lo <= 1:
        raise ValueError("bracket too loose for e^f > 1")
    # (e^f + 1)/(e^f - 1) = 1 + 2/(e^f - 1) is strictly decreasing in e^f
    coth_lo = Fraction(1, 1) + Fraction(2, 1) / (ef_hi - 1)
    coth_hi = Fraction(1, 1) + Fraction(2, 1) / (ef_lo - 1)
    half_f = f / 2
    return half_f * coth_lo, half_f * coth_hi


def _check_bracket(claim: list[Any], true_lo: Fraction, true_hi: Fraction, name: str) -> None:
    if not isinstance(claim, list) or len(claim) != 2:
        raise ValueError(f"{name} must be a 2-element rational interval [lo, hi]")
    c_lo = _req_frac(claim[0], f"{name}[0]")
    c_hi = _req_frac(claim[1], f"{name}[1]")
    if c_lo > c_hi:
        raise ValueError(f"{name}: claimed lo > hi")
    # Certified true interval [true_lo, true_hi] must lie strictly inside [c_lo, c_hi]
    if not (c_lo <= true_lo and true_hi <= c_hi):
        raise ValueError(
            f"{name} bracket mismatch: claimed [{c_lo}, {c_hi}] does not enclose "
            f"certified [{true_lo}, {true_hi}]"
        )


def verify_mode1_creation_and_misalignment(cert: dict[str, Any]) -> dict[str, Any]:
    """
    Mode 1: Verifies Eq. (1)-(4) creation work, BSC misalignment convolution inverse,
    critical angle impossibility beyond theta_c, finite-speed staircase excess,
    and intersubjectivity agreement/bias conversion.
    """
    R = _req_int(cert["R"], "R")
    if R < 1:
        raise ValueError("R must be >= 1")
    e_star = _req_frac(cert["e_star"], "e_star")
    if not (0 <= e_star <= Fraction(1, 2)):
        raise ValueError("e_star must be in [0, 1/2]")
    q = _req_frac(cert["q_sin2_half_theta"], "q_sin2_half_theta")
    if not (0 <= q <= Fraction(1, 2)):
        raise ValueError("q = sin^2(theta/2) must be in [0, 1/2]")
    prior_p = _req_frac(cert.get("prior_p", [1, 2]), "prior_p")
    if not (0 < prior_p < 1):
        raise ValueError("prior_p must be in (0, 1)")

    # Certified deficit delta = H_2(e_star)
    d_lo, d_hi = binary_entropy_bracket(e_star)
    _check_bracket(cert["delta_bracket"], d_lo, d_hi, "delta_bracket")

    # Event entropy H(epsilon) = H_2(prior_p)
    h_lo, h_hi = binary_entropy_bracket(prior_p)
    _check_bracket(cert["H_event_bracket"], h_lo, h_hi, "H_event_bracket")

    # Creation work lower bound W / (kBT ln 2) >= R * (1 - delta) * H(epsilon)
    w_min_lo = R * (1 - d_hi) * h_lo
    w_min_hi = R * (1 - d_lo) * h_hi
    _check_bracket(cert["W_min_landauer_units_bracket"], w_min_lo, w_min_hi, "W_min_landauer_units_bracket")

    # Source preservation check Eq. (1) -> Eq. (2): I_sum + I_fin - H >= R*(1-delta)*H
    if "source_preserved_check" in cert:
        sp = cert["source_preserved_check"]
        I_sum = _req_frac(sp["I_sum_bits"], "I_sum_bits")
        I_fin = _req_frac(sp["I_fin_bits"], "I_fin_bits")
        if I_fin < h_lo:
            raise ValueError("source_preserved_check: I_fin < H(epsilon)")
        if I_sum < w_min_lo:
            raise ValueError("source_preserved_check: I_sum < R*(1-delta)*H(epsilon)")
        if I_sum + I_fin - h_hi < w_min_lo - (h_hi - h_lo):
            raise ValueError("source_preserved_check failed")

    # Misalignment regime check
    expected_reachable = _req_bool(cert["reachable"], "reachable")
    if q > e_star:
        if expected_reachable:
            raise ValueError("Misalignment q > e_star MUST be unreachable (beyond theta_c)")
        # Verify impossibility: for any test e1 in [0, 1/2], composed error >= q > e_star
        test_e1 = _req_frac(cert.get("witness_e1", [0, 1]), "witness_e1")
        if not (0 <= test_e1 <= Fraction(1, 2)):
            raise ValueError("witness_e1 must be in [0, 1/2]")
        composed = test_e1 * (1 - q) + (1 - test_e1) * q
        if not (composed > e_star):
            raise ValueError("Beyond-critical impossibility witness failed")
        e1_star_val = None
    else:
        if not expected_reachable:
            raise ValueError("Misalignment q <= e_star IS reachable (at or below theta_c)")
        if q == Fraction(1, 2):
            raise ValueError("Degenerate q = 1/2 cannot yield 1 - 2q > 0")
        e1_star = (e_star - q) / (1 - 2 * q)
        claimed_e1 = _req_frac(cert["e1_star"], "e1_star")
        if claimed_e1 != e1_star:
            raise ValueError(f"e1_star mismatch: expected {e1_star}, got {claimed_e1}")
        # Exact BSC convolution check
        if e1_star * (1 - q) + (1 - e1_star) * q != e_star:
            raise ValueError("BSC convolution identity failed")
        h1_lo, h1_hi = binary_entropy_bracket(e1_star)
        w_opt_lo = R * (1 - h1_hi)
        w_opt_hi = R * (1 - h1_lo)
        _check_bracket(
            cert["W_opt_misaligned_landauer_bracket"],
            w_opt_lo,
            w_opt_hi,
            "W_opt_misaligned_landauer_bracket",
        )
        # Verify monotonicity: W_opt >= R*(1-delta) for uniform event
        if prior_p == Fraction(1, 2) and w_opt_hi < w_min_lo:
            raise ValueError("Misaligned optimal work cannot be below pointer-basis bound")
        e1_star_val = str(e1_star)

    # Intersubjectivity agreement & bias check (exact rational)
    if "intersubjectivity" in cert:
        inter = cert["intersubjectivity"]
        e_rec = _req_frac(inter["flip_error_e"], "flip_error_e")
        if not (0 <= e_rec <= Fraction(1, 2)):
            raise ValueError("flip_error_e must be in [0, 1/2]")
        exact_agr = (1 - e_rec) ** R + e_rec ** R
        exact_bias = e_rec * abs(1 - 2 * prior_p)
        if _req_frac(inter["Agr"], "Agr") != exact_agr:
            raise ValueError(f"Agr mismatch: expected {exact_agr}")
        if _req_frac(inter["Bias"], "Bias") != exact_bias:
            raise ValueError(f"Bias mismatch: expected {exact_bias}")

    # Finite-speed staircase excess c_1 / M check (exact rational bracket)
    if "staircase" in cert:
        st = cert["staircase"]
        e_st = _req_frac(st["e"], "staircase.e")
        M = _req_int(st["M_steps"], "staircase.M_steps")
        if not (0 < e_st < Fraction(1, 2)) or M < 1:
            raise ValueError("Invalid staircase parameters")
        ln_lo, ln_hi = _ln_bracket_ratio((1 - e_st) / e_st)
        factor = (Fraction(1, 2) - e_st) / Fraction(2 * M, 1)
        _check_bracket(st["excess_per_register_kBT_bracket"], ln_lo * factor, ln_hi * factor, "staircase.excess")

    return {
        "mode": "creation_and_misalignment",
        "R": R,
        "reachable": expected_reachable,
        "e1_star": e1_star_val,
    }


def noisy_bsc_k_copies_brackets(k: int, e: Fraction) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    """
    Exact certified rational brackets in nats for k conditionally independent symmetric
    BSC(e) copies of a uniform bit:
      - Marginal entropy H(E_1 ... E_k) = -sum_{j=0}^k C(k,j) p_j ln(p_j),
        where p_j = ((1-e)^j e^{k-j} + e^j (1-e)^{k-j}) / 2.
      - Mutual information I(eps : E_1 ... E_k) = H(E_1 ... E_k) - k * H_2(e) * ln 2.
      - Reversible marginal extractable work W_ext / (k_B T) = k * ln 2 - H(E_1 ... E_k).
    Returns ((I_lo, I_hi), (W_ext_lo, W_ext_hi)) in nats / k_B T.
    """
    if k < 1 or not isinstance(e, Fraction) or not (0 <= e <= Fraction(1, 2)):
        raise ValueError("Require k >= 1 and Fraction e in [0, 1/2]")
    ln2_lo, ln2_hi = ln2_bracket()
    if e == 0:
        # Marginal has 2 equiprobable strings (0^k, 1^k), so H = ln 2, I = ln 2, W_ext = (k-1)*ln 2
        return (ln2_lo, ln2_hi), ((k - 1) * ln2_lo, (k - 1) * ln2_hi)
    # Compute binomial coefficients by exact integer arithmetic
    H_lo = Fraction(0, 1)
    H_hi = Fraction(0, 1)
    binom = 1
    for j in range(k + 1):
        pj = ((1 - e) ** j * (e ** (k - j)) + (e ** j) * ((1 - e) ** (k - j))) / 2
        # -pj * ln(pj) = pj * ln(1/pj)
        l_lo, l_hi = _ln_bracket_ratio(Fraction(1, 1) / pj)
        H_lo += binom * pj * l_lo
        H_hi += binom * pj * l_hi
        binom = binom * (k - j) // (j + 1)
    # H_2(e) * ln 2 = e*ln(1/e) + (1-e)*ln(1/(1-e))
    le_lo, le_hi = _ln_bracket_ratio(Fraction(1, 1) / e)
    l1e_lo, l1e_hi = _ln_bracket_ratio(Fraction(1, 1) / (1 - e))
    hcond_lo = k * (e * le_lo + (1 - e) * l1e_lo)
    hcond_hi = k * (e * le_hi + (1 - e) * l1e_hi)
    I_lo = H_lo - hcond_hi
    I_hi = H_hi - hcond_lo
    W_lo = k * ln2_lo - H_hi
    W_hi = k * ln2_hi - H_lo
    return (I_lo, I_hi), (W_lo, W_hi)


def verify_mode2_adversary_and_erasure(cert: dict[str, Any]) -> dict[str, Any]:
    """
    Mode 2: Verifies adversary access threshold k_min = R - R_min + 1,
    inter-record parity work extraction W_ext = (k - 1) kBT ln 2 (with k_copies <= k_access),
    noisy multi-copy BSC(e) mutual information & reversible extraction W_ext,
    and Eq. (5) event-inclusive sector second law Sigma_{eA} = Sigma_A + (I_i - I_f).
    """
    R = _req_int(cert["R"], "R")
    R_min = _req_int(cert["R_min"], "R_min")
    k_access = _req_int(cert["k_access"], "k_access")
    if not (1 <= R_min <= R):
        raise ValueError("Require 1 <= R_min <= R")
    if not (0 <= k_access <= R):
        raise ValueError("Require 0 <= k_access <= R")

    k_min = R - R_min + 1
    if _req_int(cert["k_min"], "k_min") != k_min:
        raise ValueError(f"k_min mismatch: expected {k_min}")

    can_reduce = _req_bool(cert["can_reduce_objectivity"], "can_reduce_objectivity")
    true_can_reduce = k_access >= k_min
    if can_reduce != true_can_reduce:
        raise ValueError(
            f"Access threshold violated: k_access={k_access}, k_min={k_min}, "
            f"claimed can_reduce={can_reduce}"
        )

    surviving = R - k_access
    if _req_int(cert["min_surviving_records"], "min_surviving_records") != surviving:
        raise ValueError(f"min_surviving_records mismatch: expected {surviving}")
    if (not can_reduce) and surviving < R_min:
        raise ValueError("Inconsistent surviving count")
    if can_reduce and surviving >= R_min:
        raise ValueError("Reduction claimed while surviving >= R_min")

    # Inter-record parity extraction for perfect uniform copies (in units of kBT ln 2)
    if "parity_extraction" in cert:
        pe = cert["parity_extraction"]
        k_copies = _req_int(pe["k_perfect_copies"], "k_perfect_copies")
        if k_copies < 1 or k_copies > k_access:
            raise ValueError("k_perfect_copies must satisfy 1 <= k_perfect_copies <= k_access")
        w_ext_units = Fraction(k_copies - 1, 1)
        w_create_units = Fraction(k_copies, 1)
        if _req_frac(pe["W_ext_landauer_units"], "W_ext_landauer_units") != w_ext_units:
            raise ValueError(f"W_ext mismatch: expected {w_ext_units}")
        if _req_frac(pe["net_residue_landauer_units"], "net_residue_landauer_units") != (
            w_create_units - w_ext_units
        ):
            raise ValueError("Net residue must equal 1 Landauer unit")

    # Sector second law Eq. (5): Sigma_{eA} = Sigma_A + (I_i - I_f), certified from BSC(k, e)!
    if "sector_second_law" in cert:
        sl = cert["sector_second_law"]
        k_sec = _req_int(sl["k_sector_copies"], "k_sector_copies")
        e_sec = _req_frac(sl["copy_flip_error_e"], "copy_flip_error_e")
        if k_sec < 1 or k_sec > k_access:
            raise ValueError("k_sector_copies must satisfy 1 <= k_sector_copies <= k_access")
        if not (0 <= e_sec <= Fraction(1, 2)):
            raise ValueError("copy_flip_error_e must be in [0, 1/2]")
        (I_lo, I_hi), (Wext_lo, Wext_hi) = noisy_bsc_k_copies_brackets(k_sec, e_sec)
        _check_bracket(sl["I_i_nats_bracket"], I_lo, I_hi, "I_i_nats_bracket")
        if "W_ext_kBT_bracket" in sl:
            _check_bracket(sl["W_ext_kBT_bracket"], Wext_lo, Wext_hi, "W_ext_kBT_bracket")

        sigma_A = _req_frac(sl["Sigma_A_nats"], "Sigma_A_nats")
        if sigma_A < 0:
            raise ValueError("Ordinary entropy production Sigma_A must be >= 0")
        operation = sl["operation"]
        if operation == "silent_consolidation":
            if sigma_A != 0:
                raise ValueError("Silent consolidation requires Sigma_A = 0")
            # I_f = I_i -> Sigma_eA = 0 exactly
            _check_bracket(sl["I_f_nats_bracket"], I_lo, I_hi, "I_f_nats_bracket")
            _check_bracket(sl["Sigma_eA_nats_bracket"], Fraction(0, 1), Fraction(0, 1), "Sigma_eA_nats_bracket")
        elif operation == "complete_sector_erasure":
            # I_f = 0 -> Sigma_eA = Sigma_A + I_i
            _check_bracket(sl["I_f_nats_bracket"], Fraction(0, 1), Fraction(0, 1), "I_f_nats_bracket")
            _check_bracket(
                sl["Sigma_eA_nats_bracket"],
                sigma_A + I_lo,
                sigma_A + I_hi,
                "Sigma_eA_nats_bracket",
            )
        else:
            raise ValueError(f"Unknown sector operation: {operation}")

    return {
        "mode": "adversary_access_and_sector_erasure",
        "R": R,
        "R_min": R_min,
        "k_access": k_access,
        "k_min": k_min,
        "can_reduce": can_reduce,
    }


def verify_mode3_maintenance_and_speed_limit(cert: dict[str, Any]) -> dict[str, Any]:
    """
    Mode 3: Verifies Eq. (6) maintenance power P = R kBT ln 2 * gamma * g(delta),
    persistence horizon t_hor, controlled-flip (D, M) invariance, Eq. (7) speed limit
    2 * Sigma * A >= R^2 (1 - 2 e*)^2, parallel vs. sequential ratio, and constant-affinity excess.
    """
    R = _req_int(cert["R"], "R")
    if R < 1:
        raise ValueError("R must be >= 1")
    e_star = _req_frac(cert["e_star"], "e_star")
    if not (0 < e_star < Fraction(1, 2)):
        raise ValueError("e_star must be strictly in (0, 1/2) for finite nonzero g(delta)")

    # Maintenance coefficient g(delta) = (1/2)*(1 - 2*e*)*log2((1-e*)/e*)
    contrast = 1 - 2 * e_star
    lg_lo, lg_hi = log2_bracket((1 - e_star) / e_star)
    g_lo = Fraction(1, 2) * contrast * lg_lo
    g_hi = Fraction(1, 2) * contrast * lg_hi
    _check_bracket(cert["g_delta_bracket"], g_lo, g_hi, "g_delta_bracket")

    gamma = _req_frac(cert["gamma_rate"], "gamma_rate")
    if gamma <= 0:
        raise ValueError("gamma_rate must be > 0")
    # Power in units of kBT ln 2 per unit time: R * gamma * g(delta)
    _check_bracket(
        cert["P_min_landauer_per_time_bracket"],
        R * gamma * g_lo,
        R * gamma * g_hi,
        "P_min_landauer_per_time_bracket",
    )

    # Persistence horizon t_hor = (1/gamma) * ln((1 - 2*e0) / (1 - 2*e*))
    if "persistence_horizon" in cert:
        ph = cert["persistence_horizon"]
        e0 = _req_frac(ph["e0"], "persistence_horizon.e0")
        if not (0 <= e0 <= e_star):
            raise ValueError("Require 0 <= e0 <= e_star")
        ratio = (1 - 2 * e0) / (1 - 2 * e_star)
        ln_lo, ln_hi = _ln_bracket_ratio(ratio)
        _check_bracket(ph["t_hor_bracket"], ln_lo / gamma, ln_hi / gamma, "t_hor_bracket")

    # Controlled-flip (D, M) swap audit
    if "controlled_flip_witness" in cert:
        cf = cert["controlled_flip_witness"]
        p0 = _req_frac(cf["p0"], "cf.p0")
        p1 = _req_frac(cf["p1"], "cf.p1")
        if not (0 <= p0 <= 1 and 0 <= p1 <= 1):
            raise ValueError("Populations must lie in [0, 1]")
        D_before = p0 - p1
        M_before = p0 + p1 - 1
        p1_after = 1 - p1
        D_after = p0 - p1_after
        M_after = p0 + p1_after - 1
        if D_after != M_before or M_after != D_before:
            raise ValueError("Controlled flip failed exact (D, M) swap")
        if abs(D_after) + abs(M_after) != abs(D_before) + abs(M_before):
            raise ValueError("|D| + |M| not invariant")
        if _req_frac(cf["D_after"], "D_after") != D_after or _req_frac(cf["M_after"], "M_after") != M_after:
            raise ValueError("Claimed (D_after, M_after) mismatch")

    # Eq. (7) Speed limit: 2 * Sigma * A >= R^2 * (1 - 2*e*)^2
    sl = cert["speed_limit"]
    Sigma = _req_frac(sl["Sigma_nats"], "Sigma_nats")
    A = _req_frac(sl["A_activity"], "A_activity")
    if Sigma < 0 or A < 0:
        raise ValueError("Sigma and A must be >= 0")
    rhs = (R * contrast) ** 2
    lhs = 2 * Sigma * A
    admissible = _req_bool(sl["admissible"], "speed_limit.admissible")
    if (lhs >= rhs) != admissible:
        raise ValueError(
            f"Speed limit admissibility mismatch: 2*Sigma*A={lhs}, R^2*(1-2e*)^2={rhs}, "
            f"claimed admissible={admissible}"
        )

    # Parallel vs. sequential dissipation ratio check
    if "parallel_vs_sequential" in cert:
        ps = cert["parallel_vs_sequential"]
        a_cap = _req_frac(ps["a_cap"], "a_cap")
        tau = _req_frac(ps["tau"], "tau")
        if a_cap <= 0 or tau <= 0:
            raise ValueError("a_cap and tau must be > 0")
        sig_par = (R * contrast * contrast) / (2 * a_cap * tau)
        sig_seq = (R * R * contrast * contrast) / (2 * a_cap * tau)
        if _req_frac(ps["Sigma_par_min"], "Sigma_par_min") != sig_par:
            raise ValueError(f"Sigma_par_min mismatch: expected {sig_par}")
        if _req_frac(ps["Sigma_seq_min"], "Sigma_seq_min") != sig_seq:
            raise ValueError(f"Sigma_seq_min mismatch: expected {sig_seq}")
        if sig_seq != R * sig_par:
            raise ValueError("Parallel-to-sequential ratio != R")

    # Constant-affinity sharpness excess (f/2)*coth(f/2)
    if "constant_affinity" in cert:
        ca = cert["constant_affinity"]
        f_aff = _req_frac(ca["affinity_f"], "affinity_f")
        ex_lo, ex_hi = coth_half_factor_bracket(f_aff)
        _check_bracket(ca["excess_factor_bracket"], ex_lo, ex_hi, "excess_factor_bracket")

    return {
        "mode": "maintenance_and_speed_limit",
        "R": R,
        "speed_limit_admissible": admissible,
        "contrast": str(contrast),
    }


def verify_mode4_instrument_budget(cert: dict[str, Any]) -> dict[str, Any]:
    """
    Mode 4: Verifies exact SI-2019 per-event energetics & propagation arithmetic
    for Chung's two working instruments (adiabatic drift filter, calorimeter) and
    the biological Resource-Boundary comparison (ARR-2025-2AQXS44H6Z8GQAG2 / Paper 83).
    """
    instrument = cert["instrument"]
    if instrument == "adiabatic_drift_filter":
        v_z = _req_frac(cert["v_z_m_per_s"], "v_z_m_per_s")
        r_lab = _req_frac(cert["r_lab_m"], "r_lab_m")
        nu_GHz = _req_frac(cert["nu_entry_GHz"], "nu_entry_GHz")
        E_rad_meV = _req_frac(cert["E_rad_meV"], "E_rad_meV")
        c_gamma = _req_frac(cert["c_gamma"], "c_gamma")
        if v_z <= 0 or r_lab <= 0 or nu_GHz <= 0 or E_rad_meV <= 0 or c_gamma <= 0:
            raise ValueError("Drift filter parameters must be > 0")

        outrun = SI_C_M_PER_S / v_z
        _check_bracket(cert["outrun_ratio_bracket"], outrun, outrun, "outrun_ratio_bracket")

        t_flight_ns = (r_lab / SI_C_M_PER_S) * Fraction(10**9, 1)
        _check_bracket(cert["t_flight_ns_bracket"], t_flight_ns, t_flight_ns, "t_flight_ns_bracket")

        T_quantum_K = nu_GHz * SI_H_OVER_KB_K_PER_GHZ
        _check_bracket(cert["T_entry_quantum_K_bracket"], T_quantum_K, T_quantum_K, "T_entry_quantum_K_bracket")

        # Entry quantum energy in meV: h * nu / e * 1000
        hw_meV = (SI_H_J_S * nu_GHz * Fraction(10**9, 1)) / SI_E_C * Fraction(1000, 1)
        _check_bracket(cert["hw_entry_meV_bracket"], hw_meV, hw_meV, "hw_entry_meV_bracket")

        # Mean photon count N_gamma = E_rad / (h*nu)
        n_photons = E_rad_meV / hw_meV
        _check_bracket(cert["mean_photons_bracket"], n_photons, n_photons, "mean_photons_bracket")

        # Back-action variance sigma^2 = (3/4) * (h*nu) * E_rad * c_gamma (in meV^2)
        sigma2_meV2 = Fraction(3, 4) * hw_meV * E_rad_meV * c_gamma
        _check_bracket(cert["sigma2_meV2_bracket"], sigma2_meV2, sigma2_meV2, "sigma2_meV2_bracket")

        return {
            "mode": "instrument_budget_and_propagation",
            "instrument": instrument,
            "outrun_exact": str(outrun),
        }

    if instrument == "calorimeter_channel_budget":
        E_GeV = _req_frac(cert["E_GeV"], "E_GeV")
        stoch_pct = _req_frac(cert["stochastic_term_pct_sqrtGeV"], "stochastic_term_pct_sqrtGeV")
        const_pct = _req_frac(cert["constant_term_pct"], "constant_term_pct")
        res_one_pct = _req_frac(cert["single_observable_res_pct"], "single_observable_res_pct")
        res_full_pct = _req_frac(cert["full_record_res_pct"], "full_record_res_pct")
        if E_GeV <= 0 or res_full_pct <= 0 or res_one_pct <= res_full_pct:
            raise ValueError("Full record resolution must strictly improve on single observable")
        # Quadrature variance: (stoch^2 / E) + const^2
        quad_sq = (stoch_pct * stoch_pct) / E_GeV + const_pct * const_pct
        _check_bracket(cert["quadrature_res_sq_pct2_bracket"], quad_sq, quad_sq, "quadrature_res_sq_pct2_bracket")
        # Exact variance reduction factor (res_one / res_full)^2
        var_gain = (res_one_pct * res_one_pct) / (res_full_pct * res_full_pct)
        _check_bracket(cert["variance_reduction_factor_bracket"], var_gain, var_gain, "variance_reduction_factor_bracket")
        return {
            "mode": "instrument_budget_and_propagation",
            "instrument": instrument,
            "E_GeV": str(E_GeV),
        }

    if instrument == "resource_boundary_biological_bridge":
        # Links Chung's Eq. (6) maintenance power directly to physiological T = 310 K
        # and ATP hydrolysis free energy (~500 meV = 18.72 kBT) from ARR-2025-2AQXS44H6Z8GQAG2 / Paper 83!
        T_K = _req_frac(cert["T_K"], "T_K")
        R = _req_int(cert["R"], "R")
        e_star = _req_frac(cert["e_star"], "e_star")
        gamma_s = _req_frac(cert["gamma_per_s"], "gamma_per_s")
        atp_meV = _req_frac(cert["atp_free_energy_meV"], "atp_free_energy_meV")
        atp_budget_per_s = _req_frac(cert["atp_budget_per_s"], "atp_budget_per_s")
        if T_K <= 0 or R < 1 or not (0 < e_star < Fraction(1, 2)) or gamma_s <= 0 or atp_meV <= 0 or atp_budget_per_s <= 0:
            raise ValueError("Invalid resource boundary parameters")

        kBT_meV = T_K * SI_KB_OVER_E_MEV_PER_K
        l2_lo, l2_hi = ln2_bracket()
        kBTln2_lo = kBT_meV * l2_lo
        kBTln2_hi = kBT_meV * l2_hi
        lg_lo, lg_hi = log2_bracket((1 - e_star) / e_star)
        g_lo = Fraction(1, 2) * (1 - 2 * e_star) * lg_lo
        g_hi = Fraction(1, 2) * (1 - 2 * e_star) * lg_hi

        # Maintenance power in meV/s: R * kBTln2 * gamma * g(delta)
        P_lo = R * kBTln2_lo * gamma_s * g_lo
        P_hi = R * kBTln2_hi * gamma_s * g_hi
        # Equivalent ATP/s required: P / atp_meV
        atp_req_lo = P_lo / atp_meV
        atp_req_hi = P_hi / atp_meV
        _check_bracket(cert["atp_per_s_required_bracket"], atp_req_lo, atp_req_hi, "atp_per_s_required_bracket")

        sustainable = _req_bool(cert["within_resource_boundary"], "within_resource_boundary")
        if sustainable:
            if not (atp_req_hi <= atp_budget_per_s):
                raise ValueError("Claimed sustainable but required ATP/s exceeds budget")
        else:
            if not (atp_req_lo > atp_budget_per_s):
                raise ValueError("Claimed unsustainable but required ATP/s does not exceed budget")

        return {
            "mode": "instrument_budget_and_propagation",
            "instrument": instrument,
            "within_resource_boundary": sustainable,
        }

    raise ValueError(f"Unknown instrument: {instrument}")


def verify_certificate(cert: dict[str, Any]) -> dict[str, Any]:
    if not isinstance(cert, dict):
        raise ValueError("Certificate must be a JSON object")
    if cert.get("schema") != SCHEMA_VERSION:
        raise ValueError(f"Unsupported schema: {cert.get('schema')}")
    cert_id = cert.get("cert_id")
    if not isinstance(cert_id, str) or not cert_id:
        raise ValueError("cert_id must be a non-empty string")
    mode = cert.get("mode")
    if mode == "creation_and_misalignment":
        res = verify_mode1_creation_and_misalignment(cert)
    elif mode == "adversary_access_and_sector_erasure":
        res = verify_mode2_adversary_and_erasure(cert)
    elif mode == "maintenance_and_speed_limit":
        res = verify_mode3_maintenance_and_speed_limit(cert)
    elif mode == "instrument_budget_and_propagation":
        res = verify_mode4_instrument_budget(cert)
    else:
        raise ValueError(f"Unknown mode: {mode}")
    res["cert_id"] = cert_id
    res["status"] = "PASS"
    return res


def verify_directory(cert_dir: Path) -> list[dict[str, Any]]:
    files = sorted(cert_dir.glob("*.json"))
    if not files:
        raise ValueError(f"No certificate JSON files found in {cert_dir}")
    results = []
    for path in files:
        data = json.loads(path.read_text(encoding="utf-8"))
        res = verify_certificate(data)
        res["file"] = path.name
        results.append(res)
    return results


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 1:
        print("Usage: python -m src.thermo_objectivity_verifier <cert_file_or_dir>", file=sys.stderr)
        return 2
    target = Path(args[0])
    if target.is_dir():
        results = verify_directory(target)
        for r in results:
            print(f"[PASS] {r['cert_id']} ({r['mode']})")
        print(f"ALL {len(results)} CERTIFICATES VERIFIED ({SCHEMA_VERSION})")
        return 0
    if target.is_file():
        data = json.loads(target.read_text(encoding="utf-8"))
        res = verify_certificate(data)
        print(f"[PASS] {res['cert_id']} ({res['mode']})")
        return 0
    print(f"Path not found: {target}", file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
