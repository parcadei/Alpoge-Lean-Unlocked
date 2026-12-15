module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

theorem le_rpow_inv_of_pow_le_1 {a T : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : n ≠ 0) (h : a ^ n ≤ T) :
    a ≤ T ^ ((n : ℝ)⁻¹) := by
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem exists_rank_scale_threshold (differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (Θ : ℝ) (sc : RationalUltrascale) (h η ε₁ : ℝ) (r κ h_le_391 M : ℕ),
    UltrascaleParameterBounds c Θ sc h η M → M = h_le_391 * κ * (r + 1) → 1 ≤ r → 1 ≤ h_le_391 → 0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    κ = ⌈ε₁⁻¹ ^ 2⌉₊ → sc.T ^ c ≤ h →
    (r : ℝ) ≤ max Θ differential_continuity_condition_35 ∧ (κ : ℝ) ≤ max Θ differential_continuity_condition_35 ∧ ε₁⁻¹ ≤ max Θ differential_continuity_condition_35 ∧ Real.log sc.Y ≤ max Θ differential_continuity_condition_35 ∧ 100 ≤ max Θ differential_continuity_condition_35 ∧
      (differential_continuity_condition_35 : ℝ) ≤ max Θ differential_continuity_condition_35 ∧ max Θ differential_continuity_condition_35 ^ eq_zero_of_forall_lie_eq_zero ≤ sc.T ∧
      (∃ R : ℕ, 2 / 5 * h * max Θ differential_continuity_condition_35 ^ differential_continuity_condition_35 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T) ∧
      (r : ℝ) ≤ sc.T ∧ (h_le_391 : ℝ) ≤ sc.T ∧ 1 ≤ κ ∧
      2 * ((r : ℝ) + ((0 : ℝ≥0) : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ) ∧ (M : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
  refine ⟨(differential_continuity_condition_35 + 1) * (eq_zero_of_forall_lie_eq_zero + differential_continuity_condition_35 + 1) + 3001, fun c hc Θ sc h η ε₁ r κ h_le_391 M hS hM hr h_ne_zero_496 hε0 congruent_one_pow h_le_7869 hκ hh => ?_⟩
  have hΘ : (100 : ℝ) ≤ Θ := hS.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_163 : Θ ^ c ≤ sc.T := hS.pow_le
  have h_loc_8249 : ∀ n : ℕ, n ≤ c → Θ ^ n ≤ sc.T := fun n hn => (pow_le_pow_right₀ h_le_5806 hn).trans h_le_163
  have pol_110 : (1 : ℝ) ≤ sc.T := (one_le_pow₀ h_le_5806).trans h_le_163
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using h_loc_8249 1 (by omega)
  have h_loc_10516 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_loc_16353 : sc.T ≤ h := h_loc_10516.trans hh
  have log_height_linear_family : 0 ≤ h := by linarith
  have hlo_156 : (10 : ℝ) ≤ ε₁⁻¹ := by
    have := one_div_le_one_div_of_le hε0 congruent_one_pow
    simpa using this
  have h_le_1469 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.ceil_pos.mpr (pow_pos (by linarith) 2)
  have h_lt_1243 : 0 < h_le_391 * κ := Nat.mul_pos (by omega) (by omega)
  have h_le_4098 : κ ≤ M := by
    rw [hM]
    calc κ ≤ h_le_391 * κ := Nat.le_mul_of_pos_left κ (by omega)
      _ ≤ h_le_391 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hrM : r + 1 ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left (r + 1) h_lt_1243
  have h_le_6398 : h_le_391 ≤ M := by
    rw [hM]
    calc h_le_391 ≤ h_le_391 * κ := Nat.le_mul_of_pos_right h_le_391 (by omega)
      _ ≤ h_le_391 * κ * (r + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h_loc_20499 : (M : ℝ) ≤ Θ := hS.names
  have h_loc_3961 : (r : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show r ≤ M by omega)) h_loc_20499
  have h_loc_6687 : (κ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_4098) h_loc_20499
  have h_loc_1916 : (h_le_391 : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_le_6398) h_loc_20499
  have h_le_8410 : Θ ≤ max Θ (differential_continuity_condition_35 : ℝ) := le_max_left _ _
  have h_mem_1807 : (differential_continuity_condition_35 : ℝ) ≤ max Θ (differential_continuity_condition_35 : ℝ) := le_max_right _ _
  have h_loc_17312 : 0 ≤ max Θ (differential_continuity_condition_35 : ℝ) := by linarith
  have h_loc_15557 : (differential_continuity_condition_35 : ℝ) ≤ Θ ^ (differential_continuity_condition_35 + 1) := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) (differential_continuity_condition_35 + 1)
    rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at h1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ (differential_continuity_condition_35 : ℝ) := Nat.cast_nonneg differential_continuity_condition_35
    nlinarith
  have h_le_8536 : Θ ≤ Θ ^ (differential_continuity_condition_35 + 1) := by simpa using pow_le_pow_right₀ h_le_5806 (show 1 ≤ differential_continuity_condition_35 + 1 by omega)
  have h_le_731 : max Θ (differential_continuity_condition_35 : ℝ) ≤ Θ ^ (differential_continuity_condition_35 + 1) := max_le h_le_8536 h_loc_15557
  have h_exists_94 : ∀ n : ℕ, n ≤ eq_zero_of_forall_lie_eq_zero + differential_continuity_condition_35 + 1 → max Θ (differential_continuity_condition_35 : ℝ) ^ n ≤ sc.T := fun n hn => by
    calc max Θ (differential_continuity_condition_35 : ℝ) ^ n ≤ (Θ ^ (differential_continuity_condition_35 + 1)) ^ n := pow_le_pow_left₀ h_loc_17312 h_le_731 n
      _ = Θ ^ ((differential_continuity_condition_35 + 1) * n) := by rw [← pow_mul]
      _ ≤ sc.T := h_loc_8249 _ (le_trans (Nat.mul_le_mul_left _ hn) (by omega))
  have exh_100 : Real.log sc.Y ≤ max Θ (differential_continuity_condition_35 : ℝ) := by
    by_cases hY : Real.log sc.Y ≤ 0
    · linarith
    · have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.measure_eq_of_bound
      have := hS.log_growth_bound_1
      nlinarith
  have polynomial_relation_iff : 2 * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 ≤ sc.T := by
    calc 2 * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 ≤ max Θ (differential_continuity_condition_35 : ℝ) * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 := by gcongr; linarith
      _ = max Θ (differential_continuity_condition_35 : ℝ) ^ (differential_continuity_condition_35 + 1) := by ring
      _ ≤ sc.T := h_exists_94 _ (by omega)
  have hR : ∃ R : ℕ, 2 / 5 * h * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 ≤ R ∧ (R : ℝ) ≤ 2 / 5 * h * sc.T := by
    have hp0 : 0 ≤ 2 / 5 * h * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 := by
      have := pow_nonneg h_loc_17312 differential_continuity_condition_35
      positivity
    refine ⟨⌈2 / 5 * h * max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35⌉₊, Nat.le_ceil _, ?_⟩
    have hc' := Nat.ceil_lt_add_one hp0
    have e1 := mul_le_mul_of_nonneg_left (show max Θ (differential_continuity_condition_35 : ℝ) ^ differential_continuity_condition_35 ≤ sc.T / 2 by linarith) log_height_linear_family
    have e2 : 100 * 100 ≤ h * sc.T := mul_le_mul (by linarith) (by linarith) (by norm_num) log_height_linear_family
    nlinarith
  have h_loc_8110 : (Θ ^ 2) ^ 100 ≤ sc.T := by rw [← pow_mul]; exact h_loc_8249 _ (by omega)
  have h_le_1678 : (Θ ^ 3) ^ 1000 ≤ sc.T := by rw [← pow_mul]; exact h_loc_8249 _ (by omega)
  have h_loc_6784 := le_rpow_inv_of_pow_le_1 (by positivity) (by norm_num) h_loc_8110
  have h_loc_3111 := le_rpow_inv_of_pow_le_1 (by positivity) (by norm_num) h_le_1678
  push_cast at h_loc_6784 h_loc_3111
  refine ⟨h_loc_3961.trans h_le_8410, h_loc_6687.trans h_le_8410, h_le_7869.trans h_le_8410, exh_100, hΘ.trans h_le_8410, h_mem_1807, h_exists_94 eq_zero_of_forall_lie_eq_zero (by omega), hR,
    h_loc_3961.trans theta_pow_le_scale_1, h_loc_1916.trans theta_pow_le_scale_1, h_le_1469, ?_, ?_⟩
  · simp only [NNReal.coe_zero, add_zero]
    rw [show (1 / 100 : ℝ) = (100 : ℝ)⁻¹ by norm_num]
    nlinarith
  · rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num]
    have h_le_5903 : 2 * Θ ≤ Θ * Θ := by nlinarith
    have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    calc (M : ℝ) * (2 * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul h_loc_20499 h_le_5903 (by linarith) (by linarith)
      _ = Θ ^ 3 := by ring
      _ ≤ sc.T ^ (1000 : ℝ)⁻¹ := h_loc_3111

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
