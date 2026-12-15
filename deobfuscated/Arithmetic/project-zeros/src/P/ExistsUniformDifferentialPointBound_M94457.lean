module
public import P.FiniteMeasureScaleBounds_M03453

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.NonnegativeMeasureBounds_3

open com_125 Ari_102 MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1

theorem exists_uniform_differential_point_bound : ∃ c : ℕ, ∀ {sc : RationalUltrascale} {h η β Θ : ℝ} {r M : ℕ} {k₀ : ℤ}, FiniteScaleParameters h η β r k₀ →
    ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions c Θ sc h η M → (coordinates_of_weight_operator β r : ℝ) ≤ Θ → 1 / β ≤ Θ →
    (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    sc.T ≤ ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) ∧
    ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) ≤ sc.G ∧
    sc.G ^ 100 ≤ sc.ω.Λ ∧
    (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (coordinates_of_weight_operator β r : ℝ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
    prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧
    2 / ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 ∧
    0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  refine ⟨3000, ?_⟩
  intro sc h η β Θ r M k₀ hN hE h_loc_1937 hβ
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_ne_zero_1056 : 0 < β := hN.beta_condition
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.one_le_rank
  have h_loc_6619 : 1200 * (r : ℝ) ≤ (coordinates_of_weight_operator β r : ℝ) := by
    have h1 : 60 * (r : ℝ) / β ≤ (coordinates_of_weight_operator β r : ℝ) := Nat.le_ceil _
    have h2 : 1200 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_ne_zero_1056]; nlinarith [hN.beta_le_one_twentieth]
    linarith
  have hΘ : (1200 : ℝ) ≤ Θ := by linarith
  have h_loc_3961 : 1200 * (r : ℝ) ≤ Θ := by linarith
  have theta_pow_le_scale_1 : Θ ^ 3000 ≤ sc.T := hE.power_le_tensor_height
  have combined_bound_eq : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg (by linarith) _) theta_pow_le_scale_1 (by norm_num)
    have h2 : (Θ ^ 3000) ^ (1 / 1000 : ℝ) = Θ ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    rw [h2] at h1; exact h1
  have h_loc_3391 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hsq : 1200 ≤ Θ ^ 2 := by nlinarith
  have h_le_1350 : 1200 * Θ ≤ Θ ^ 3 := by
    calc 1200 * Θ ≤ Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hsq (by linarith)
      _ = Θ ^ 3 := by ring
  have h_le_7948 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) theta_pow_le_scale_1
  have h_loc_2794 : sc.T ≤ h := le_trans (le_self_pow₀ pol_110 (by norm_num)) hE.cubic_splitting_bound
  have hρ : (scale_threshold β r : ℝ) = (coordinates_of_weight_operator β r : ℝ) + 2 * r := by simp [scale_threshold]
  have h_le_5827 : (1200 : ℝ) ≤ (scale_threshold β r : ℝ) := by rw [hρ]; nlinarith
  have h_loc_341 : (scale_threshold β r : ℝ) ≤ 2 * Θ := by rw [hρ]; nlinarith
  have h_ne_zero_861 : 0 ≤ scale_by_seven_fifths h * scale_threshold β r :=
    mul_nonneg (by unfold scale_by_seven_fifths; linarith [hN.h_pos]) (Nat.cast_nonneg _)
  have hA : ((Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r) : ℝ≥0) : ℝ) = 7 / 5 * h * scale_threshold β r := by
    rw [Real.coe_toNNReal _ h_ne_zero_861]; rfl
  have h_loc_16353 : 100 ≤ h * sc.T := by nlinarith
  have hG : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.bound_eq_trans
  have h_loc_5913 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hE.power_bound
  · have hinv : (((scale_threshold β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      exact inv_le_one_of_one_le₀ (by linarith)
    have h_le_4404 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_le_4404]; nlinarith
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  · rw [hA]; unfold prime_power_residue_family_condition.neg_mul_error_bound
    have hinv : sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hB : 2 * sc.T ≤ 7 / 5 * h * scale_threshold β r := by nlinarith
    have hB0 : 0 < 7 / 5 * h * (scale_threshold β r : ℝ) := by nlinarith
    rw [div_le_iff₀ hB0]
    calc (2 : ℝ) = sc.T⁻¹ * (2 * sc.T) := by field_simp
      _ ≤ sc.T⁻¹ * (7 / 5 * h * scale_threshold β r) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) * (7 / 5 * h * scale_threshold β r) := mul_le_mul_of_nonneg_right hinv hB0.le
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_nonneg adj_101.le _

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.NonnegativeMeasureBounds_3
