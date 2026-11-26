"""Generate the 16 canonical certificates (C01-C16) for Paper 84 (THERMO-OBJECTIVITY-CERT-1.0)."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path
from typing import Any

from src.thermo_objectivity_verifier import (
    SCHEMA_VERSION,
    SI_C_M_PER_S,
    SI_E_C,
    SI_H_J_S,
    SI_H_OVER_KB_K_PER_GHZ,
    SI_KB_OVER_E_MEV_PER_K,
    _ln_bracket_ratio,
    binary_entropy_bracket,
    coth_half_factor_bracket,
    ln2_bracket,
    log2_bracket,
    noisy_bsc_k_copies_brackets,
    verify_certificate,
)


def _fr(x: Fraction) -> list[int]:
    return [x.numerator, x.denominator]


def _tight_bracket(lo: Fraction, hi: Fraction, scale: int = 10**6) -> list[list[int]]:
    """Round [lo, hi] outward to clean rationals with denominator `scale` that strictly enclose [lo, hi]."""
    n_lo = (lo.numerator * scale) // lo.denominator
    n_hi = (hi.numerator * scale + hi.denominator - 1) // hi.denominator
    b_lo = Fraction(n_lo, scale)
    b_hi = Fraction(n_hi, scale)
    if b_lo > lo:
        b_lo = Fraction(n_lo - 1, scale)
    if b_hi < hi:
        b_hi = Fraction(n_hi + 1, scale)
    return [_fr(b_lo), _fr(b_hi)]


def build_certificates() -> list[dict[str, Any]]:
    certs: list[dict[str, Any]] = []

    # --- Mode 1: creation_and_misalignment (C01 - C04) ---
    # C01: Pointer-basis creation (theta = 0, q = 0), uniform bit, R = 10, e* = 1/10, staircase M = 20
    def make_m1(
        cid: str,
        desc: str,
        R: int,
        e_star: Fraction,
        q: Fraction,
        prior_p: Fraction,
        add_staircase: tuple[Fraction, int] | None = None,
        add_source_preserved: bool = False,
    ) -> dict[str, Any]:
        d_lo, d_hi = binary_entropy_bracket(e_star)
        h_lo, h_hi = binary_entropy_bracket(prior_p)
        w_lo = R * (1 - d_hi) * h_lo
        w_hi = R * (1 - d_lo) * h_hi
        reachable = q <= e_star
        c: dict[str, Any] = {
            "schema": SCHEMA_VERSION,
            "cert_id": cid,
            "mode": "creation_and_misalignment",
            "description": desc,
            "R": R,
            "e_star": _fr(e_star),
            "q_sin2_half_theta": _fr(q),
            "prior_p": _fr(prior_p),
            "delta_bracket": _tight_bracket(d_lo, d_hi),
            "H_event_bracket": _tight_bracket(h_lo, h_hi),
            "W_min_landauer_units_bracket": _tight_bracket(w_lo, w_hi),
            "reachable": reachable,
            "intersubjectivity": {
                "flip_error_e": _fr(e_star),
                "Agr": _fr((1 - e_star) ** R + e_star ** R),
                "Bias": _fr(e_star * abs(1 - 2 * prior_p)),
            },
        }
        if reachable:
            e1_star = (e_star - q) / (1 - 2 * q)
            h1_lo, h1_hi = binary_entropy_bracket(e1_star)
            c["e1_star"] = _fr(e1_star)
            c["W_opt_misaligned_landauer_bracket"] = _tight_bracket(R * (1 - h1_hi), R * (1 - h1_lo))
        else:
            c["witness_e1"] = [0, 1]
        if add_source_preserved:
            c["source_preserved_check"] = {
                "I_sum_bits": _fr(Fraction((w_hi.numerator * 1000 + w_hi.denominator) // w_hi.denominator, 1000)),
                "I_fin_bits": [1, 1] if prior_p == Fraction(1, 2) else _fr(h_hi),
            }
        if add_staircase is not None:
            e_st, M = add_staircase
            ln_lo, ln_hi = _ln_bracket_ratio((1 - e_st) / e_st)
            fac = (Fraction(1, 2) - e_st) / Fraction(2 * M, 1)
            c["staircase"] = {
                "e": _fr(e_st),
                "M_steps": M,
                "excess_per_register_kBT_bracket": _tight_bracket(ln_lo * fac, ln_hi * fac),
            }
        return c

    certs.append(
        make_m1(
            "C01",
            "Pointer-basis creation (q=0), uniform bit, R=10, e*=1/10, with 20-step finite-speed staircase",
            R=10,
            e_star=Fraction(1, 10),
            q=Fraction(0, 1),
            prior_p=Fraction(1, 2),
            add_staircase=(Fraction(1, 10), 20),
            add_source_preserved=True,
        )
    )
    certs.append(
        make_m1(
            "C02",
            "Sub-critical misaligned recording (q=1/20 < e*=1/10), R=8, exact BSC inverse e1*=1/18",
            R=8,
            e_star=Fraction(1, 10),
            q=Fraction(1, 20),
            prior_p=Fraction(1, 2),
        )
    )
    certs.append(
        make_m1(
            "C03",
            "Exact critical angle boundary q=e*=1/8 (theta_c), inner error e1*=0 hits Landauer ceiling W=R kBT ln 2",
            R=12,
            e_star=Fraction(1, 8),
            q=Fraction(1, 8),
            prior_p=Fraction(1, 2),
        )
    )
    certs.append(
        make_m1(
            "C04",
            "Super-critical misalignment q=1/6 > e*=1/10 (beyond theta_c): objectivity unreachable at any work, biased prior p=1/4",
            R=6,
            e_star=Fraction(1, 10),
            q=Fraction(1, 6),
            prior_p=Fraction(1, 4),
        )
    )

    # --- Mode 2: adversary_access_and_sector_erasure (C05 - C08) ---
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C05",
            "mode": "adversary_access_and_sector_erasure",
            "description": "Access impossibility below threshold: R=12, R_min=5 -> k_min=8, adversary has k=7 < 8 (5 survive)",
            "R": 12,
            "R_min": 5,
            "k_access": 7,
            "k_min": 8,
            "can_reduce_objectivity": False,
            "min_surviving_records": 5,
            "parity_extraction": {
                "k_perfect_copies": 7,
                "W_ext_landauer_units": [6, 1],
                "net_residue_landauer_units": [1, 1],
            },
        }
    )
    (I_perf_lo, I_perf_hi), (W8_lo, W8_hi) = noisy_bsc_k_copies_brackets(8, Fraction(0, 1))
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C06",
            "mode": "adversary_access_and_sector_erasure",
            "description": "Exact access threshold k=k_min=8 reduces R=12 below R_min=5 via silent CNOT consolidation (Sigma_eA = 0)",
            "R": 12,
            "R_min": 5,
            "k_access": 8,
            "k_min": 8,
            "can_reduce_objectivity": True,
            "min_surviving_records": 4,
            "sector_second_law": {
                "operation": "silent_consolidation",
                "k_sector_copies": 8,
                "copy_flip_error_e": [0, 1],
                "Sigma_A_nats": [0, 1],
                "I_i_nats_bracket": _tight_bracket(I_perf_lo, I_perf_hi),
                "I_f_nats_bracket": _tight_bracket(I_perf_lo, I_perf_hi),
                "Sigma_eA_nats_bracket": [[0, 1], [0, 1]],
            },
        }
    )
    (I10_lo, I10_hi), (W10_lo, W10_hi) = noisy_bsc_k_copies_brackets(10, Fraction(0, 1))
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C07",
            "mode": "adversary_access_and_sector_erasure",
            "description": "Complete sector erasure of k=10 perfect copies: extracts 9 kBT ln 2 while dissipating exactly 1 bit (I_i = ln 2)",
            "R": 10,
            "R_min": 1,
            "k_access": 10,
            "k_min": 10,
            "can_reduce_objectivity": True,
            "min_surviving_records": 0,
            "parity_extraction": {
                "k_perfect_copies": 10,
                "W_ext_landauer_units": [9, 1],
                "net_residue_landauer_units": [1, 1],
            },
            "sector_second_law": {
                "operation": "complete_sector_erasure",
                "k_sector_copies": 10,
                "copy_flip_error_e": [0, 1],
                "Sigma_A_nats": [0, 1],
                "I_i_nats_bracket": _tight_bracket(I10_lo, I10_hi),
                "I_f_nats_bracket": [[0, 1], [0, 1]],
                "W_ext_kBT_bracket": _tight_bracket(W10_lo, W10_hi),
                "Sigma_eA_nats_bracket": _tight_bracket(I10_lo, I10_hi),
            },
        }
    )
    (I2_lo, I2_hi), (W2_lo, W2_hi) = noisy_bsc_k_copies_brackets(2, Fraction(1, 10))
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C08",
            "mode": "adversary_access_and_sector_erasure",
            "description": "Noisy k=2 BSC(e=0.1) reversible marginal extraction (Chung Sec. VI): W_ext ~ 0.222 kBT, Sigma_A = 0, Sigma_eA = I(eps:E1 E2) ~ 0.514 nats",
            "R": 5,
            "R_min": 4,
            "k_access": 2,
            "k_min": 2,
            "can_reduce_objectivity": True,
            "min_surviving_records": 3,
            "sector_second_law": {
                "operation": "complete_sector_erasure",
                "k_sector_copies": 2,
                "copy_flip_error_e": [1, 10],
                "Sigma_A_nats": [0, 1],
                "I_i_nats_bracket": _tight_bracket(I2_lo, I2_hi),
                "I_f_nats_bracket": [[0, 1], [0, 1]],
                "W_ext_kBT_bracket": _tight_bracket(W2_lo, W2_hi),
                "Sigma_eA_nats_bracket": _tight_bracket(I2_lo, I2_hi),
            },
        }
    )

    # --- Mode 3: maintenance_and_speed_limit (C09 - C12) ---
    def make_m3(
        cid: str,
        desc: str,
        R: int,
        e_star: Fraction,
        gamma: Fraction,
        Sigma: Fraction,
        A: Fraction,
        admissible: bool,
        e0: Fraction | None = None,
        cf: tuple[Fraction, Fraction] | None = None,
        par_seq: tuple[Fraction, Fraction] | None = None,
        aff_f: Fraction | None = None,
    ) -> dict[str, Any]:
        contrast = 1 - 2 * e_star
        lg_lo, lg_hi = log2_bracket((1 - e_star) / e_star)
        g_lo = Fraction(1, 2) * contrast * lg_lo
        g_hi = Fraction(1, 2) * contrast * lg_hi
        c: dict[str, Any] = {
            "schema": SCHEMA_VERSION,
            "cert_id": cid,
            "mode": "maintenance_and_speed_limit",
            "description": desc,
            "R": R,
            "e_star": _fr(e_star),
            "gamma_rate": _fr(gamma),
            "g_delta_bracket": _tight_bracket(g_lo, g_hi),
            "P_min_landauer_per_time_bracket": _tight_bracket(R * gamma * g_lo, R * gamma * g_hi),
            "speed_limit": {
                "Sigma_nats": _fr(Sigma),
                "A_activity": _fr(A),
                "admissible": admissible,
            },
        }
        if e0 is not None:
            ratio = (1 - 2 * e0) / (1 - 2 * e_star)
            ln_lo, ln_hi = _ln_bracket_ratio(ratio)
            c["persistence_horizon"] = {
                "e0": _fr(e0),
                "t_hor_bracket": _tight_bracket(ln_lo / gamma, ln_hi / gamma),
            }
        if cf is not None:
            p0, p1 = cf
            c["controlled_flip_witness"] = {
                "p0": _fr(p0),
                "p1": _fr(p1),
                "D_after": _fr(p0 + p1 - 1),
                "M_after": _fr(p0 - p1),
            }
        if par_seq is not None:
            a_cap, tau = par_seq
            c["parallel_vs_sequential"] = {
                "a_cap": _fr(a_cap),
                "tau": _fr(tau),
                "Sigma_par_min": _fr((R * contrast * contrast) / (2 * a_cap * tau)),
                "Sigma_seq_min": _fr((R * R * contrast * contrast) / (2 * a_cap * tau)),
            }
        if aff_f is not None:
            ex_lo, ex_hi = coth_half_factor_bracket(aff_f)
            c["constant_affinity"] = {
                "affinity_f": _fr(aff_f),
                "excess_factor_bracket": _tight_bracket(ex_lo, ex_hi),
            }
        return c

    certs.append(
        make_m3(
            "C09",
            "Speed-limit saturation boundary at R=10, e*=1/10 (contrast 4/5): 2*Sigma*A = 64 exactly, with persistence horizon & (D,M) swap",
            R=10,
            e_star=Fraction(1, 10),
            gamma=Fraction(1, 100),
            Sigma=Fraction(4, 1),
            A=Fraction(8, 1),
            admissible=True,
            e0=Fraction(1, 50),
            cf=(Fraction(4, 5), Fraction(4, 5)),
            par_seq=(Fraction(2, 1), Fraction(5, 1)),
            aff_f=Fraction(1, 5),
        )
    )
    certs.append(
        make_m3(
            "C10",
            "Sub-bound speed-limit violation witness (2*Sigma*A = 60 < 64) at R=10, e*=1/10: ruled out for independent zero-gap broadcasting",
            R=10,
            e_star=Fraction(1, 10),
            gamma=Fraction(1, 10),
            Sigma=Fraction(3, 1),
            A=Fraction(10, 1),
            admissible=False,
        )
    )
    certs.append(
        make_m3(
            "C11",
            "High-fidelity maintenance divergence (e*=1/100) vs relaxed constant-affinity drive (f=2)",
            R=5,
            e_star=Fraction(1, 100),
            gamma=Fraction(1, 1),
            Sigma=Fraction(25, 1),
            A=Fraction(1, 1),
            admissible=True,
            e0=Fraction(0, 1),
            par_seq=(Fraction(1, 1), Fraction(1, 1)),
            aff_f=Fraction(2, 1),
        )
    )
    certs.append(
        make_m3(
            "C12",
            "Relaxed-deficit regime (e*=1/4, contrast 1/2) with zero-gap thermal invariance witness (p0=p1=1/2)",
            R=20,
            e_star=Fraction(1, 4),
            gamma=Fraction(1, 50),
            Sigma=Fraction(5, 1),
            A=Fraction(10, 1),
            admissible=True,
            cf=(Fraction(1, 2), Fraction(1, 2)),
            aff_f=Fraction(1, 10),
        )
    )

    # --- Mode 4: instrument_budget_and_propagation (C13 - C16) ---
    # C13: Adiabatic drift filter reference point (18.6 keV, 1 T, 28 GHz, 0.66 meV, v_z = 2.6e5 m/s, r = 10 m)
    v_z = Fraction(260000, 1)
    r_lab = Fraction(10, 1)
    nu_GHz = Fraction(28, 1)
    E_rad = Fraction(66, 100)
    c_gam = Fraction(97, 100)
    outrun = SI_C_M_PER_S / v_z
    t_ns = (r_lab / SI_C_M_PER_S) * Fraction(10**9, 1)
    T_q = nu_GHz * SI_H_OVER_KB_K_PER_GHZ
    hw_meV = (SI_H_J_S * nu_GHz * Fraction(10**9, 1)) / SI_E_C * Fraction(1000, 1)
    n_ph = E_rad / hw_meV
    sig2 = Fraction(3, 4) * hw_meV * E_rad * c_gam
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C13",
            "mode": "instrument_budget_and_propagation",
            "instrument": "adiabatic_drift_filter",
            "description": "Chung Sec. IX adiabatic magnetic drift filter reference point (1 T, 28 GHz, 0.66 meV, r=10 m)",
            "v_z_m_per_s": _fr(v_z),
            "r_lab_m": _fr(r_lab),
            "nu_entry_GHz": _fr(nu_GHz),
            "E_rad_meV": _fr(E_rad),
            "c_gamma": _fr(c_gam),
            "outrun_ratio_bracket": _tight_bracket(outrun, outrun, scale=1000),
            "t_flight_ns_bracket": _tight_bracket(t_ns, t_ns, scale=1000),
            "T_entry_quantum_K_bracket": _tight_bracket(T_q, T_q, scale=10000),
            "hw_entry_meV_bracket": _tight_bracket(hw_meV, hw_meV, scale=10**6),
            "mean_photons_bracket": _tight_bracket(n_ph, n_ph, scale=10000),
            "sigma2_meV2_bracket": _tight_bracket(sig2, sig2, scale=10**6),
        }
    )

    # C14: Total-absorption calorimeter per-event budget at 20 GeV (2.1% single vs 1.29% full, 5.5%/sqrt(E) (+) 0.3%)
    E_GeV = Fraction(20, 1)
    stoch = Fraction(55, 10)
    const = Fraction(3, 10)
    res_one = Fraction(21, 10)
    res_full = Fraction(129, 100)
    quad_sq = (stoch * stoch) / E_GeV + const * const
    var_gain = (res_one * res_one) / (res_full * res_full)
    certs.append(
        {
            "schema": SCHEMA_VERSION,
            "cert_id": "C14",
            "mode": "instrument_budget_and_propagation",
            "instrument": "calorimeter_channel_budget",
            "description": "Chung Sec. IX total-absorption calorimeter hadron shower at 20 GeV (2.1% one-observable vs 1.29% full record)",
            "E_GeV": _fr(E_GeV),
            "stochastic_term_pct_sqrtGeV": _fr(stoch),
            "constant_term_pct": _fr(const),
            "single_observable_res_pct": _fr(res_one),
            "full_record_res_pct": _fr(res_full),
            "quadrature_res_sq_pct2_bracket": _tight_bracket(quad_sq, quad_sq, scale=10000),
            "variance_reduction_factor_bracket": _tight_bracket(var_gain, var_gain, scale=10000),
        }
    )

    # C15 & C16: Resource-Boundary Biological Bridge (ARR-2025-2AQXS44H6Z8GQAG2 + Paper 83 Mito-Polariton synthesis)
    # Physiological T = 310 K, ATP free energy = 500 meV, single-mitochondrion budget = 5e5 ATP/s
    def make_bio(
        cid: str,
        desc: str,
        R: int,
        e_star: Fraction,
        gamma_s: Fraction,
        atp_budget: Fraction,
        sustainable: bool,
    ) -> dict[str, Any]:
        T_K = Fraction(310, 1)
        atp_meV = Fraction(500, 1)
        kBT_meV = T_K * SI_KB_OVER_E_MEV_PER_K
        l2_lo, l2_hi = ln2_bracket()
        lg_lo, lg_hi = log2_bracket((1 - e_star) / e_star)
        g_lo = Fraction(1, 2) * (1 - 2 * e_star) * lg_lo
        g_hi = Fraction(1, 2) * (1 - 2 * e_star) * lg_hi
        req_lo = (R * kBT_meV * l2_lo * gamma_s * g_lo) / atp_meV
        req_hi = (R * kBT_meV * l2_hi * gamma_s * g_hi) / atp_meV
        return {
            "schema": SCHEMA_VERSION,
            "cert_id": cid,
            "mode": "instrument_budget_and_propagation",
            "instrument": "resource_boundary_biological_bridge",
            "description": desc,
            "T_K": _fr(T_K),
            "R": R,
            "e_star": _fr(e_star),
            "gamma_per_s": _fr(gamma_s),
            "atp_free_energy_meV": _fr(atp_meV),
            "atp_budget_per_s": _fr(atp_budget),
            "atp_per_s_required_bracket": _tight_bracket(req_lo, req_hi, scale=1000),
            "within_resource_boundary": sustainable,
        }

    certs.append(
        make_bio(
            "C15",
            "Resource-Boundary Regime II sustainable biological objectivity: R=100, e*=1/10, gamma=10^4 s^-1 at T=310 K (< 5e5 ATP/s)",
            R=100,
            e_star=Fraction(1, 10),
            gamma_s=Fraction(10**4, 1),
            atp_budget=Fraction(5 * 10**5, 1),
            sustainable=True,
        )
    )
    certs.append(
        make_bio(
            "C16",
            "Resource-Boundary horizon breach: R=1000, e*=1/100, gamma=10^6 s^-1 at T=310 K exceeds 5e5 ATP/s mitochondrion budget",
            R=1000,
            e_star=Fraction(1, 100),
            gamma_s=Fraction(10**6, 1),
            atp_budget=Fraction(5 * 10**5, 1),
            sustainable=False,
        )
    )

    return certs


def main() -> None:
    out_dir = Path(__file__).resolve().parent.parent / "certificates"
    out_dir.mkdir(parents=True, exist_ok=True)
    certs = build_certificates()
    for c in certs:
        res = verify_certificate(c)
        path = out_dir / f"{c['cert_id']}.json"
        path.write_text(json.dumps(c, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote & verified {path.name}: {res['mode']} -> {res['status']}")
    print(f"Generated and verified {len(certs)} certificates in {out_dir}")


if __name__ == "__main__":
    main()
