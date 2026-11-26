/-
  ThermoObjectivityCert.lean
  Constructive Lean 4.35.0 formalization of the exact algebraic, combinatorial,
  and thermodynamic core of the Thermodynamic Budget of Objectivity
  (Chung, arXiv:2611.34909v1, Nov 2026) and its Resource-Boundary synthesis.
  Zero sorry, zero custom axioms, zero Classical.choice, zero warnings.
-/

namespace ThermoObjectivityCert

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

/-! ### Exact Rational Arithmetic (constructive, zero Classical.choice) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩

def divPosNat (c : Int) (m : Nat) (hm : 0 < m) : Q := ⟨c, m, hm⟩

def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den

infix:50 " ≤q " => le

theorem divPosNat_anti_monotone
    (c : Int) (hc : 0 ≤ c) (M1 M2 : Nat) (hM1 : 0 < M1) (hM2 : 0 < M2) (hle : M1 ≤ M2) :
    divPosNat c M2 hM2 ≤q divPosNat c M1 hM1 := by
  unfold le divPosNat
  dsimp only
  have hcast : (M1 : Int) ≤ (M2 : Int) := Int.ofNat_le.mpr hle
  exact Int.mul_le_mul_of_nonneg_left hcast hc

end Q

/-! ### Theorem 1: Nonnegativity & Linearity of Creation Work Lower Bound (Eq. 2) -/
theorem creation_work_linear_lower_bound
    (R : Nat) (kBTln2 oneMinusDelta H W : Int)
    (hk : 0 ≤ kBTln2) (hd : 0 ≤ oneMinusDelta) (hH : 0 ≤ H)
    (hW : W ≥ (R : Int) * kBTln2 * oneMinusDelta * H) :
    0 ≤ (R : Int) * kBTln2 * oneMinusDelta * H ∧ W ≥ 0 := by
  have hR : (0 : Int) ≤ (R : Int) := Int.natCast_nonneg R
  have h1 : 0 ≤ (R : Int) * kBTln2 := Int.mul_nonneg hR hk
  have h2 : 0 ≤ (R : Int) * kBTln2 * oneMinusDelta := Int.mul_nonneg h1 hd
  have h3 : 0 ≤ (R : Int) * kBTln2 * oneMinusDelta * H := Int.mul_nonneg h2 hH
  exact ⟨h3, Int.le_trans h3 hW⟩

/-! ### Theorem 2: Free-Energy Decomposition with Preserved Source (Eq. 1 -> Eq. 2) -/
theorem creation_per_fragment_sum_preserved
    (I_sum I_fin H req : Int)
    (h_frag : I_sum ≥ req) (h_src : I_fin ≥ H) :
    I_sum + I_fin - H ≥ req := by
  omega

/-! ### Theorem 3: Finite-Speed Staircase Excess c_1 / M Decreases with M (Sec. IV) -/
/-- For `c_1 = kBT * L * (1/2 - e) / 2` (represented with exact denominator `4*D_scale`,
    numerator `c_num = kBT * L * (D_e - 2*e) ≥ 0`), increasing the staircase step count
    `0 < M1 ≤ M2` monotonically decreases the excess per register: `c_1 / M2 ≤q c_1 / M1`. -/
theorem staircase_excess_decreases_with_steps
    (kBT L halfMinusE : Int) (M1 M2 : Nat)
    (hk : 0 ≤ kBT) (hL : 0 ≤ L) (he : 0 ≤ halfMinusE)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hle : M1 ≤ M2) :
    let c_num := kBT * L * halfMinusE
    0 ≤ c_num ∧
    Q.divPosNat c_num M2 hM2 ≤q Q.divPosNat c_num M1 hM1 := by
  dsimp only
  have hc : 0 ≤ kBT * L * halfMinusE :=
    Int.mul_nonneg (Int.mul_nonneg hk hL) he
  exact ⟨hc, Q.divPosNat_anti_monotone _ hc M1 M2 hM1 hM2 hle⟩

/-! ### Theorem 4: Exact BSC Convolution Inverse for Misaligned Recording (Eq. 4) -/
theorem misalignment_bsc_inverse_identity
    (D e_star q e1_star : Int)
    (hdef : e1_star * (D - 2 * q) = D * (e_star - q)) :
    e1_star * (D - q) + (D - e1_star) * q = D * e_star := by
  have h2q : e1_star * (2 * q) = 2 * (e1_star * q) := by
    rw [← Int.mul_assoc, Int.mul_comm e1_star 2, Int.mul_assoc]
  have h1 : e1_star * (D - q) + (D - e1_star) * q = e1_star * (D - 2 * q) + D * q := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, h2q]
    omega
  rw [h1, hdef, Int.mul_sub]
  omega

/-! ### Theorem 5: Critical-Angle Impossibility Beyond θ_c (Eq. 3) -/
theorem misalignment_beyond_critical_impossible
    (D e_star q e1 : Int)
    (hD : 0 < D) (hq_half : 2 * q < D) (he1 : 0 ≤ e1) (hbeyond : e_star < q) :
    D * e_star < e1 * (D - q) + (D - e1) * q := by
  have h2q : e1 * (2 * q) = 2 * (e1 * q) := by
    rw [← Int.mul_assoc, Int.mul_comm e1 2, Int.mul_assoc]
  have hrewrite : e1 * (D - q) + (D - e1) * q = D * q + e1 * (D - 2 * q) := by
    rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, h2q]
    omega
  rw [hrewrite]
  have hpos : 0 ≤ e1 * (D - 2 * q) := Int.mul_nonneg he1 (by omega)
  have hstrict : D * e_star < D * q := Int.mul_lt_mul_of_pos_left hbeyond hD
  omega

/-! ### Theorem 6: Monotonicity of Inner Error e1*(q) Below θ_c (Eq. 4) -/
theorem misalignment_inner_error_monotone
    (D e_star q1 q2 : Int)
    (he_half : 2 * e_star ≤ D) (hq : q1 ≤ q2) :
    (e_star - q2) * (D - 2 * q1) ≤ (e_star - q1) * (D - 2 * q2) := by
  have hdiff : (e_star - q1) * (D - 2 * q2) - (e_star - q2) * (D - 2 * q1)
      = (q2 - q1) * (D - 2 * e_star) := by
    have a1 : (e_star - q1) * (D - 2 * q2) = e_star * D - 2 * e_star * q2 - q1 * D + 2 * q1 * q2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : e_star * (2 * q2) = 2 * e_star * q2 := by
        rw [← Int.mul_assoc, Int.mul_comm e_star 2]
      have t2 : q1 * (2 * q2) = 2 * q1 * q2 := by
        rw [← Int.mul_assoc, Int.mul_comm q1 2]
      omega
    have a2 : (e_star - q2) * (D - 2 * q1) = e_star * D - 2 * e_star * q1 - q2 * D + 2 * q1 * q2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : e_star * (2 * q1) = 2 * e_star * q1 := by
        rw [← Int.mul_assoc, Int.mul_comm e_star 2]
      have t2 : q2 * (2 * q1) = 2 * q1 * q2 := by
        rw [← Int.mul_assoc, Int.mul_comm q2 2, Int.mul_assoc, Int.mul_comm q2 q1, ← Int.mul_assoc]
      omega
    have a3 : (q2 - q1) * (D - 2 * e_star) = q2 * D - 2 * e_star * q2 - q1 * D + 2 * e_star * q1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have t1 : q2 * (2 * e_star) = 2 * e_star * q2 := Int.mul_comm q2 (2 * e_star)
      have t2 : q1 * (2 * e_star) = 2 * e_star * q1 := Int.mul_comm q1 (2 * e_star)
      omega
    omega
  have hnn : 0 ≤ (q2 - q1) * (D - 2 * e_star) := Int.mul_nonneg (by omega) (by omega)
  omega

/-! ### Theorem 7: Access Threshold Impossibility (Sec. VI) -/
theorem access_threshold_impossibility
    (R R_min k : Nat) (hR : R_min ≤ R) (hk : k < R - R_min + 1) :
    R - k ≥ R_min := by
  omega

/-! ### Theorem 8: Access Threshold Tightness (Sec. VI) -/
theorem access_threshold_tightness
    (R R_min : Nat) (h1 : 1 ≤ R_min) (h2 : R_min ≤ R) :
    let k_min := R - R_min + 1
    k_min ≤ R ∧ R - k_min = R_min - 1 ∧ R - k_min < R_min := by
  dsimp only
  exact ⟨by omega, by omega, by omega⟩

/-! ### Theorem 9: Inter-Record Parity Work Extraction Balance (Sec. VI) -/
theorem inter_record_extraction_balance
    (k : Nat) (L : Int) (hk : 1 ≤ k) (hL : 0 ≤ L) :
    let W_create := (k : Int) * L
    let W_ext := ((k - 1 : Nat) : Int) * L
    W_create - W_ext = L ∧ (2 ≤ k → L ≤ W_ext) := by
  dsimp only
  have hcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hcast]
  constructor
  · rw [Int.sub_mul]; omega
  · intro hk2
    have hge1 : (1 : Int) ≤ (k : Int) - 1 := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right hge1 hL
    simpa [Int.one_mul] using hmul

/-! ### Theorem 10: Event-Inclusive Sector Second Law (Eq. 5) -/
theorem sector_second_law_erasure_and_consolidation
    (Sigma_A I_i I_f : Int) (hSA : 0 ≤ Sigma_A) :
    let Sigma_eA := Sigma_A + (I_i - I_f)
    (I_f = 0 → Sigma_eA ≥ I_i) ∧
    (Sigma_A = 0 ∧ I_f = I_i → Sigma_eA = 0) := by
  dsimp only
  constructor
  · intro hf; omega
  · intro ⟨h1, h2⟩; omega

/-! ### Theorem 11: Zero-Gap Thermal Permutation No-Go (Sec. VIII) -/
theorem zero_gap_permutation_no_record (m : Int) :
    let p0 := m
    let p1 := m
    let p0_flip := 2 * m - p0
    let p1_flip := 2 * m - p1
    (p0 - p1 = 0) ∧ (p0 + p1 - 2 * m = 0) ∧
    (p0_flip - p1_flip = 0) ∧ (p0_flip + p1_flip - 2 * m = 0) := by
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Theorem 12: Controlled-Flip Swap of Contrast D and Polarization M (Sec. VIII) -/
theorem controlled_flip_swaps_contrast_and_polarization
    (D p0 p1 : Int) :
    let Dc := p0 - p1
    let M  := p0 + p1 - D
    let Dc' := p0 - (D - p1)
    let M'  := p0 + (D - p1) - D
    Dc' = M ∧ M' = Dc ∧ Int.natAbs Dc' + Int.natAbs M' = Int.natAbs Dc + Int.natAbs M := by
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have e1 : p0 - (D - p1) = p0 + p1 - D := by omega
  have e2 : p0 + (D - p1) - D = p0 - p1 := by omega
  rw [e1, e2, Nat.add_comm]

/-! ### Theorem 13: Two-Branch Cauchy-Schwarz + Branch-Averaging Speed Limit (Eq. 7) -/
theorem sq_ge_of_sq_ge_nonneg {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x ≥ y * y) :
    x ≥ y := by
  by_cases hxy : y ≤ x
  · exact hxy
  · have hlt : x < y := by omega
    have p1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left (by omega) hx
    have p2 : x * y < y * y := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega

/-- Complete branch-averaged speed limit for a uniform event:
    from per-branch optimal-transport bounds `Σ_b * A_b ≥ 2 * L_b^2` (`b ∈ {0, 1}`),
    conversion bound `L_0 + L_1 ≥ B ≥ 0`, and uniform branch averages
    `2 * Σ = Σ_0 + Σ_1`, `2 * A = A_0 + A_1`, proves BOTH
    `(Σ_0 + Σ_1) * (A_0 + A_1) ≥ 2 * B^2` AND `2 * Σ * A ≥ B^2`! -/
theorem speed_limit_branch_cauchy_schwarz
    (S0 A0 L0 S1 A1 L1 B Sigma A : Int)
    (hS0 : 0 ≤ S0) (hA0 : 0 ≤ A0) (hL0 : 0 ≤ L0)
    (hS1 : 0 ≤ S1) (hA1 : 0 ≤ A1) (hL1 : 0 ≤ L1) (hB : 0 ≤ B)
    (hb0 : S0 * A0 ≥ 2 * (L0 * L0))
    (hb1 : S1 * A1 ≥ 2 * (L1 * L1))
    (hL : L0 + L1 ≥ B)
    (hSig : 2 * Sigma = S0 + S1) (hAct : 2 * A = A0 + A1) :
    (S0 + S1) * (A0 + A1) ≥ 2 * (B * B) ∧ 2 * (Sigma * A) ≥ B * B := by
  have hcross_sq : (S0 * A1 + S1 * A0) * (S0 * A1 + S1 * A0) ≥ (4 * L0 * L1) * (4 * L0 * L1) := by
    have hdiff_sq : (S0 * A1 - S1 * A0) * (S0 * A1 - S1 * A0) ≥ 0 := int_sq_nonneg _
    have r1 : (S0 * A1) * (S1 * A0) = (S0 * A0) * (S1 * A1) := by
      have step1 : (S0 * A1) * (S1 * A0) = S0 * (A1 * (S1 * A0)) := Int.mul_assoc S0 A1 (S1 * A0)
      have step2 : A1 * (S1 * A0) = A0 * (S1 * A1) := by
        rw [Int.mul_comm S1 A0, ← Int.mul_assoc A1 A0 S1, Int.mul_comm A1 A0,
            Int.mul_assoc A0 A1 S1, Int.mul_comm A1 S1]
      rw [step1, step2, ← Int.mul_assoc S0 A0 (S1 * A1)]
    have r2 : (S1 * A0) * (S0 * A1) = (S0 * A0) * (S1 * A1) := by
      rw [Int.mul_comm (S1 * A0) (S0 * A1), r1]
    have hid : (S0 * A1 + S1 * A0) * (S0 * A1 + S1 * A0)
        = (S0 * A1 - S1 * A0) * (S0 * A1 - S1 * A0) + 4 * ((S0 * A0) * (S1 * A1)) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, r1, r2]
      omega
    have hprod : (S0 * A0) * (S1 * A1) ≥ (2 * (L0 * L0)) * (2 * (L1 * L1)) := by
      have p1 : (S0 * A0) * (S1 * A1) ≥ (2 * (L0 * L0)) * (S1 * A1) :=
        Int.mul_le_mul_of_nonneg_right hb0 (Int.mul_nonneg hS1 hA1)
      have p2 : (2 * (L0 * L0)) * (S1 * A1) ≥ (2 * (L0 * L0)) * (2 * (L1 * L1)) :=
        Int.mul_le_mul_of_nonneg_left hb1 (Int.mul_nonneg (by omega) (int_sq_nonneg L0))
      exact Int.le_trans p2 p1
    have h16 : 4 * ((2 * (L0 * L0)) * (2 * (L1 * L1))) = (4 * L0 * L1) * (4 * L0 * L1) := by
      have lhs_eq : 4 * ((2 * (L0 * L0)) * (2 * (L1 * L1))) = 16 * ((L0 * L0) * (L1 * L1)) := by
        have e1 : (2 * (L0 * L0)) * (2 * (L1 * L1)) = 4 * ((L0 * L0) * (L1 * L1)) := by
          rw [Int.mul_assoc 2 (L0 * L0) (2 * (L1 * L1)),
              ← Int.mul_assoc (L0 * L0) 2 (L1 * L1),
              Int.mul_comm (L0 * L0) 2,
              Int.mul_assoc 2 (L0 * L0) (L1 * L1),
              ← Int.mul_assoc 2 2 ((L0 * L0) * (L1 * L1))]
          rfl
        rw [e1, ← Int.mul_assoc 4 4 ((L0 * L0) * (L1 * L1))]
        rfl
      have rhs_eq : (4 * L0 * L1) * (4 * L0 * L1) = 16 * ((L0 * L0) * (L1 * L1)) := by
        have e1 : (4 * L0 * L1) * (4 * L0 * L1) = ((4 * L0) * (4 * L0)) * (L1 * L1) := by
          rw [Int.mul_assoc (4 * L0) L1 (4 * L0 * L1),
              ← Int.mul_assoc L1 (4 * L0) L1,
              Int.mul_comm L1 (4 * L0),
              Int.mul_assoc (4 * L0) L1 L1,
              ← Int.mul_assoc (4 * L0) (4 * L0) (L1 * L1)]
        have e2 : (4 * L0) * (4 * L0) = 16 * (L0 * L0) := by
          rw [Int.mul_assoc 4 L0 (4 * L0),
              ← Int.mul_assoc L0 4 L0,
              Int.mul_comm L0 4,
              Int.mul_assoc 4 L0 L0,
              ← Int.mul_assoc 4 4 (L0 * L0)]
          rfl
        rw [e1, e2, Int.mul_assoc 16 (L0 * L0) (L1 * L1)]
      rw [lhs_eq, rhs_eq]
    rw [hid]
    have h4 : 4 * ((S0 * A0) * (S1 * A1)) ≥ 4 * ((2 * (L0 * L0)) * (2 * (L1 * L1))) :=
      Int.mul_le_mul_of_nonneg_left hprod (by omega)
    omega
  have hcross : S0 * A1 + S1 * A0 ≥ 4 * L0 * L1 :=
    sq_ge_of_sq_ge_nonneg
      (Int.add_nonneg (Int.mul_nonneg hS0 hA1) (Int.mul_nonneg hS1 hA0))
      (Int.mul_nonneg (Int.mul_nonneg (by omega) hL0) hL1)
      hcross_sq
  have hexp : (S0 + S1) * (A0 + A1) = S0 * A0 + S1 * A1 + (S0 * A1 + S1 * A0) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hLsq : (L0 + L1) * (L0 + L1) ≥ B * B := by
    have p1 : (L0 + L1) * (L0 + L1) ≥ B * (L0 + L1) :=
      Int.mul_le_mul_of_nonneg_right hL (Int.add_nonneg hL0 hL1)
    have p2 : B * (L0 + L1) ≥ B * B :=
      Int.mul_le_mul_of_nonneg_left hL hB
    exact Int.le_trans p2 p1
  have h2L : 2 * ((L0 + L1) * (L0 + L1)) = 2 * (L0 * L0) + 2 * (L1 * L1) + 4 * L0 * L1 := by
    have e0 : (L0 + L1) * (L0 + L1) = L0 * L0 + L1 * L1 + 2 * (L0 * L1) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm L1 L0]
      omega
    have e1 : 4 * L0 * L1 = 4 * (L0 * L1) := Int.mul_assoc 4 L0 L1
    rw [e0, e1, Int.mul_add, Int.mul_add]
    omega
  have h2B : 2 * ((L0 + L1) * (L0 + L1)) ≥ 2 * (B * B) :=
    Int.mul_le_mul_of_nonneg_left hLsq (by omega)
  have hsum_bound : (S0 + S1) * (A0 + A1) ≥ 2 * (B * B) := by omega
  have havg : (S0 + S1) * (A0 + A1) = 4 * (Sigma * A) := by
    rw [← hSig, ← hAct]
    rw [Int.mul_assoc 2 Sigma (2 * A), ← Int.mul_assoc Sigma 2 A,
        Int.mul_comm Sigma 2, Int.mul_assoc 2 Sigma A, ← Int.mul_assoc 2 2 (Sigma * A)]
    rfl
  exact ⟨hsum_bound, by omega⟩

/-! ### Theorem 14: Parallel vs. Sequential Speed-Limit Factor-of-R Advantage (Sec. VIII) -/
theorem parallel_vs_sequential_dissipation_ratio
    (R : Nat) (B_sq two_a_tau Sigma_par Sigma_seq : Int)
    (hR : 1 ≤ R) (hB : 0 ≤ B_sq) (ha : 0 < two_a_tau)
    (hpar : Sigma_par * two_a_tau = (R : Int) * B_sq)
    (hseq : Sigma_seq * two_a_tau = (R : Int) * (R : Int) * B_sq) :
    Sigma_seq = (R : Int) * Sigma_par ∧ Sigma_par ≤ Sigma_seq := by
  have hmul : Sigma_seq * two_a_tau = ((R : Int) * Sigma_par) * two_a_tau := by
    rw [hseq, Int.mul_assoc (R : Int) Sigma_par two_a_tau, hpar, ← Int.mul_assoc]
  have heq : Sigma_seq = (R : Int) * Sigma_par :=
    Int.eq_of_mul_eq_mul_right (Int.ne_of_gt ha) hmul
  have hpar_nn : 0 ≤ Sigma_par := by
    have h1 : 0 ≤ Sigma_par * two_a_tau := by
      rw [hpar]
      exact Int.mul_nonneg (Int.natCast_nonneg R) hB
    by_cases hp : 0 ≤ Sigma_par
    · exact hp
    · have hneg : Sigma_par < 0 := by omega
      have hlt : Sigma_par * two_a_tau < 0 := by
        have := Int.mul_lt_mul_of_pos_right hneg ha
        simpa using this
      omega
  refine ⟨heq, ?_⟩
  rw [heq]
  have hR1 : (1 : Int) ≤ (R : Int) := by omega
  have hle := Int.mul_le_mul_of_nonneg_right hR1 hpar_nn
  simpa [Int.one_mul] using hle

/-! ### Theorem 15: Window Emergence Rate Geometric-Mean Bound (Sec. VIII) -/
theorem emergence_rate_geometric_mean_bound
    (R : Nat) (contrast tau sigma_bar a_bar : Int)
    (hspeed : 2 * (sigma_bar * tau) * (a_bar * tau) ≥ ((R : Int) * contrast) * ((R : Int) * contrast)) :
    ((R : Int) * contrast) * ((R : Int) * contrast) ≤ 2 * sigma_bar * a_bar * (tau * tau) := by
  have hre : 2 * (sigma_bar * tau) * (a_bar * tau) = 2 * sigma_bar * a_bar * (tau * tau) := by
    rw [← Int.mul_assoc 2 sigma_bar tau, Int.mul_assoc (2 * sigma_bar) tau (a_bar * tau),
        Int.mul_comm tau (a_bar * tau), Int.mul_assoc a_bar tau tau,
        ← Int.mul_assoc (2 * sigma_bar) a_bar (tau * tau)]
  omega

/-! ### Theorem 16: Maintenance Power Positivity and Thermal Relaxation Vanishing (Eq. 6) -/
theorem maintenance_power_properties
    (R : Nat) (kBTln2 gamma oneMinus2e logRatio : Int)
    (hk : 0 < kBTln2) (hg : 0 < gamma) (he : 0 ≤ oneMinus2e) (hl : 0 ≤ logRatio) :
    0 ≤ (R : Int) * kBTln2 * gamma * oneMinus2e * logRatio ∧
    (oneMinus2e = 0 → (R : Int) * kBTln2 * gamma * oneMinus2e * logRatio = 0) := by
  constructor
  · exact Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg R) (Int.le_of_lt hk))
        (Int.le_of_lt hg)) he) hl
  · intro h0; rw [h0]; simp

/-! ### Theorem 17: Thermodynamic Intersubjectivity Agreement Bounds (Sec. II) -/
theorem agreement_upper_bound_scaled (D e : Nat) (he : e ≤ D) :
    ∀ R : Nat, 1 ≤ R → (D - e) ^ R + e ^ R ≤ D ^ R := by
  intro R hR
  induction R with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp
      omega
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      have hprev := ih hk
      have h1 : (D - e) ^ (m + 2) = (D - e) ^ (m + 1) * (D - e) := Nat.pow_succ _ _
      have h2 : e ^ (m + 2) = e ^ (m + 1) * e := Nat.pow_succ _ _
      have h3 : D ^ (m + 2) = D ^ (m + 1) * D := Nat.pow_succ _ _
      rw [h1, h2, h3]
      have hle1 : (D - e) ^ (m + 1) * (D - e) ≤ (D - e) ^ (m + 1) * D :=
        Nat.mul_le_mul_left _ (Nat.sub_le D e)
      have hle2 : e ^ (m + 1) * e ≤ e ^ (m + 1) * D :=
        Nat.mul_le_mul_left _ he
      have hsum : (D - e) ^ (m + 1) * D + e ^ (m + 1) * D = ((D - e) ^ (m + 1) + e ^ (m + 1)) * D := by
        rw [Nat.add_mul]
      have hfinal : ((D - e) ^ (m + 1) + e ^ (m + 1)) * D ≤ D ^ (m + 1) * D :=
        Nat.mul_le_mul_right D hprev
      omega

/-! ### Theorem 18: Adiabatic Drift-Filter Outrun Ratio & Escape Arithmetic (Sec. IX) -/
theorem drift_filter_flight_arithmetic :
    let c : Nat := 299792458
    let vz : Nat := 260000
    let r_nm : Nat := 10000000000
    (1153 * vz < c ∧ c < 1154 * vz) ∧
    (33 * c < r_nm ∧ r_nm < 34 * c) := by
  decide

end ThermoObjectivityCert
