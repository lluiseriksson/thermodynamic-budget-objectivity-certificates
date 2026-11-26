# Thermodynamic Budget of Objectivity — Constructive Lean 4 & Zero-Float Certificates (`THERMO-OBJECTIVITY-CERT-1.0`)

**Author:** Lluis Eriksson (`AIRR-FOUNDER-1.0`)  
**Target Paper:** Wonyong Chung (Princeton University), *"The thermodynamic budget of objectivity"*, `arXiv:2611.34909v1` (25 Nov 2026), with quantitative bridge to the biological Resource-Boundary framework (`ARR-2025-2AQXS44H6Z8GQAG2`).

## Highlights
- **Lean 4.35.0 (`lean/ThermoObjectivityCert.lean`):** 18 constructive theorems (`0 sorry`, `0` custom axioms, `0 Classical.choice`, `0` warnings) formalizing Eqs. (1)–(7), the exact BSC misalignment inverse and critical-angle impossibility, adversary access threshold, inter-record parity extraction, sector second law, zero-gap permutation no-go & $(D,M)$ swap, two-branch Cauchy–Schwarz speed limit, parallel-vs-sequential factor-$R$ advantage, maintenance power, intersubjectivity agreement bounds, and SI-2019 drift-filter flight arithmetic.
- **Zero-Float Exact Rational Verifier (`src/thermo_objectivity_verifier.py`):** 4 verification modes (`creation_and_misalignment`, `adversary_access_and_sector_erasure`, `maintenance_and_speed_limit`, `instrument_budget_and_propagation`) using exact `Fraction` arithmetic and certified rational series brackets for $\ln$, $\log_2$, $H_2$, and $(f/2)\coth(f/2)$.
- **16 Canonical Certificates (`certificates/C01.json`–`C16.json`):** 16/16 verified.
- **33 Pytest Tests (`tests/test_verifier.py`):** 33/33 passing (including zero-float AST audit and 15 adversarial forgery-rejection checks).

## Reproduction
```bash
(cd lean && lake build)
python -m src.thermo_objectivity_verifier certificates
pytest -q
```

## Licensing & AI Disclosure
- **Manuscript & Figures:** `CC-BY-4.0`
- **Code, Lean Proofs, & Certificates:** `MIT`
- Prepared by Lluis Eriksson with Google Antigravity; all proofs and exact certificates are machine-checked independently by Lean 4.35.0 and Python exact arithmetic.
