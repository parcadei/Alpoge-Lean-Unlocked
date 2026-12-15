module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ConcatenateIntervalsSmul_M00426

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

set_option maxHeartbeats 800000 in
theorem exists_uniform_modulus_constants (hH : galois_field_measure_condition) : ∃ (h_arg_3977 : ℕ) (C : ℝ), ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    cartier_image_condition (box_siegel_family q₁ Y.y) (10 * R + Θ ^ C) (10 * (D + sc.T ^ c)) (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
  refine ⟨0, 5, fun ce _ => ⟨1260, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em hy Y
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : sc.T ≠ 0 := ne_of_gt (by linarith)
  have hΘ : (100 : ℝ) ≤ Θ := hy.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hc1 : 1 ≤ c := by omega
  have h_loc_18456 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_5806 hk).trans hy.step.pow_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := by simpa using h_loc_18456 1 hc1
  have h_le_4227 : Θ ^ 4 ≤ sc.T := h_loc_18456 4 (by omega)
  have hme_102 : ∀ k : ℕ, k ≤ c → sc.T ^ k ≤ sc.T ^ c := fun k hk => pow_le_pow_right₀ pol_110 hk
  have hh : sc.T ≤ h := by
    have := hy.exists_normal_closure_valuations.scale_pow_le_2
    exact (by simpa using hme_102 1 hc1 : sc.T ≤ sc.T ^ c).trans this
  have h_le_3732 : (1 : ℝ) ≤ h := by linarith
  have h_loc_16353 : (100 : ℝ) ≤ h * sc.T := by nlinarith
  have h_loc_7722 : (1 : ℝ) ≤ h * sc.T := by linarith
  have continuous_matrix_eq_2 : (100 : ℝ) ^ 5 ≤ sc.T := by
    refine le_trans ?_ (h_loc_18456 5 (by omega))
    exact pow_le_pow_left₀ (by norm_num) hΘ 5
  have h_ne_zero_1243 : (10 : ℝ) ^ 10 ≤ sc.T := by norm_num at continuous_matrix_eq_2 ⊢; linarith
  have h_loc_10516 : sc.T * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hh (by linarith)
  set S : ℝ := (h * sc.T) ^ 9 with hS
  set S₁ : ℝ := 300 * sc.T with hS₁
  set δ' : ℝ := sc.T ^ (-(9 / 10 : ℝ)) / 300 with prime_measure_eq_3
  have h_loc_13634 : 0 < sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have h_loc_21124 : sc.T⁻¹ ≤ sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_18574 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_5794 : δ' ≤ 1 := by rw [prime_measure_eq_3]; linarith
  have prime_bound_le : 0 ≤ δ' := by rw [prime_measure_eq_3]; positivity
  have h_le_3491 : 300 * sc.T ≤ h * sc.T := by nlinarith
  have h_le_1033 : (300 * sc.T) ^ 8 ≤ (h * sc.T) ^ 8 := pow_le_pow_left₀ (by linarith) h_le_3491 8
  have h_le_4672 : (h * sc.T) ^ 8 ≤ (h * sc.T) ^ 9 := pow_le_pow_right₀ h_loc_7722 (by norm_num)
  have h_lt_15 : (300 * sc.T) ^ 8 ≤ S := h_le_1033.trans h_le_4672
  have h_loc_2028 : SeparatedScaleBounds S S₁ δ' := by
    refine ⟨?_, ?_, ?_, h_lt_15, ?_, h_le_5794, ?_⟩
    · have : h * sc.T ≤ (h * sc.T) ^ 9 := le_self_pow₀ h_loc_7722 (by norm_num)
      linarith
    · rw [hS₁]; norm_num at h_ne_zero_1243 ⊢; linarith
    · have h1 : (1 : ℝ) ≤ S₁ := by rw [hS₁]; linarith
      exact (le_self_pow₀ h1 (by norm_num)).trans h_lt_15
    · rw [hS₁, prime_measure_eq_3, one_div, mul_inv]
      have : (300 : ℝ)⁻¹ * sc.T⁻¹ ≤ (300 : ℝ)⁻¹ * sc.T ^ (-(9 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_loc_21124 (by norm_num)
      linarith
    · refine ⟨sc.ω, ?_⟩
      rw [hS, ← pow_mul]
      exact (pow_le_pow_right₀ h_loc_7722 (by omega)).trans hy.exists_normal_closure_valuations.bound_trans_eq
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_le_2317 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q₁)
  have h_loc_11956 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_4636 : (q₁ : ℝ) ≤ q := by nlinarith [hy.family_eq]
  have hlq : Real.log q ≤ Θ := hy.measure_eq_1
  have h_lt_1202 : 0 ≤ Real.log q := Real.log_nonneg tangent_size_one_of_height_axioms
  have h_le_6038 : Real.log q₁ ≤ Real.log q := Real.log_le_log (by linarith) h_loc_4636
  have h_le_6482 : 0 ≤ Real.log q₁ := Real.log_nonneg h_le_2317
  have hM : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hy.step.names
  have height_bound_scaled_monomial : Real.log ((∏ _α : σ₀ × Fin (r + 1), (q : ℝ)) * ∏ _α : σ₀ × Fin (r + 1), (q₁ : ℝ)) ≤
      (2 * Θ) ^ 2 := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q ≤ Θ * Θ :=
      mul_le_mul hM hlq h_lt_1202 (by linarith)
    have h2 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * Real.log q₁ ≤ Θ * Θ :=
      mul_le_mul hM (h_le_6038.trans hlq) h_le_6482 (by linarith)
    nlinarith
  have hθ : (((1 / 10 : ℝ≥0)) : ℝ) = 1 / 10 := by norm_num
  have hlo_156 : (((10 : ℝ≥0)) : ℝ) = 10 := by norm_num
  have exh_100 : Real.log (2 * Θ / δ') ≤ 3 * Θ := by
    have hpos : 0 < 2 * Θ / δ' := by rw [prime_measure_eq_3]; positivity
    have hle : 2 * Θ / δ' ≤ sc.T ^ 3 := by
      rw [prime_measure_eq_3, div_le_iff₀ (by positivity)]
      have h1 : sc.T ^ 3 * (sc.T ^ (-(9 / 10 : ℝ)) / 300) ≥ sc.T ^ 3 * (sc.T⁻¹ / 300) := by
        have : sc.T⁻¹ / 300 ≤ sc.T ^ (-(9 / 10 : ℝ)) / 300 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : sc.T ^ 3 * (sc.T⁻¹ / 300) = sc.T * sc.T / 300 := by
        field_simp
      nlinarith
    calc Real.log (2 * Θ / δ') ≤ Real.log (sc.T ^ 3) := Real.log_le_log hpos hle
      _ = 3 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * Θ := by
        have h_loc_3903 : Real.log sc.T ≤ Θ := by
          refine le_trans ?_ hy.step.hT
          exact Real.log_le_log (by linarith) (by nlinarith)
        linarith
  have hK : 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤
      1300 * Θ ^ 2 := by
    rw [hθ]
    have h1 : 0 ≤ 420 * Θ := by linarith
    have h2 : 420 * Θ * (1 + Real.log (2 * Θ / δ')) ≤ 420 * Θ * (1 + 3 * Θ) :=
      mul_le_mul_of_nonneg_left (by linarith) h1
    have h3 : 100 * ((1 : ℝ) / 10 + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) =
        420 * Θ * (1 + Real.log (2 * Θ / δ')) := by ring
    nlinarith
  have h_le_1350 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have h_le_2888 : Θ ≤ Θ ^ 2 := by nlinarith
  have h_le_4466 : 10000 * Θ ^ 2 ≤ Θ ^ 4 := by
    have : Θ ^ 4 = Θ ^ 2 * Θ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h_le_1350 (by positivity)
  have h_loc_3391 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hΘ 3
  have h_le_1837 : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 5 := by
    have : Θ ^ 5 = Θ ^ 2 * Θ ^ 3 := by ring
    rw [this, mul_comm]; exact mul_le_mul_of_nonneg_left h_loc_3391 (by positivity)
  have hR : R ≤ Θ := hy.le_iff_of_bounded_relation
  have hRS : R ≤ S₁ := by rw [hS₁]; linarith
  have hRK : R + 100 * (((1 / 10 : ℝ≥0) : ℝ) + 2) * (2 * Θ) * (1 + Real.log (2 * Θ / δ')) + 10 ≤ S₁ := by
    rw [hS₁]; linarith
  have hD0 : D ≤ h * sc.T := hy.d_le_mul
  have polynomial_relation_iff : (10 : ℝ) ^ 20 ≤ sc.T ^ 2 := by
    calc (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 := by norm_num
      _ ≤ sc.T ^ 2 := pow_le_pow_left₀ (by norm_num) h_ne_zero_1243 2
  have hX : (10 : ℝ) ^ 20 ≤ h * sc.T := by nlinarith
  have h_mem_1551 : Real.log S ≤ 9 * sc.T := by
    have : Real.log S ≤ 9 * Θ := by
      rw [hS, Real.log_pow]; push_cast; linarith [hy.step.hT]
    linarith
  have hS1 : (1 : ℝ) ≤ S := by rw [hS]; exact one_le_pow₀ h_loc_7722
  have h_ne_zero_861 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) (Real.log_nonneg hS1)
  have hA : S₁ ^ 6 * Real.log S ≤ 9 * 300 ^ 6 * sc.T ^ 7 := by
    have abv_100 : 0 ≤ S₁ ^ 6 := by positivity
    calc S₁ ^ 6 * Real.log S ≤ S₁ ^ 6 * (9 * sc.T) := mul_le_mul_of_nonneg_left h_mem_1551 abv_100
      _ = 9 * 300 ^ 6 * sc.T ^ 7 := by rw [hS₁]; ring
  have h_le_1057 : sc.T ^ 7 ≤ (h * sc.T) ^ 4 := by
    have e1 : sc.T ^ 7 ≤ sc.T ^ 8 := pow_le_pow_right₀ pol_110 (by norm_num)
    have e2 : sc.T ^ 8 = (sc.T * sc.T) ^ 4 := by ring
    have spe_100 : (sc.T * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h_loc_10516 4
    linarith
  have hX1 : h * sc.T ≤ (h * sc.T) ^ 4 := le_self_pow₀ h_loc_7722 (by norm_num)
  have h_le_7900 : (10 : ℝ) ^ 100 ≤ (h * sc.T) ^ 5 := by
    calc (10 : ℝ) ^ 100 = ((10 : ℝ) ^ 20) ^ 5 := by norm_num
      _ ≤ (h * sc.T) ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
  have h_loc_7209 : 0 ≤ (h * sc.T) ^ 4 := by positivity
  have h_loc_17227 : S = (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by rw [hS]; ring
  have h_loc_15676 : (10 : ℝ) ^ 100 * (h * sc.T) ^ 4 ≤ (h * sc.T) ^ 4 * (h * sc.T) ^ 5 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left h_le_7900 h_loc_7209
  have h_le_6526 : D + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have h_mem_2232 : D ≤ S / 10 ^ 9 := by linarith
  have h_loc_14297 := FiniteIndexData.product_modulus_family_bound (q := fun _ : σ₀ × Fin (r + 1) => q) h_loc_2028 (1 / 10)
    (by rw [hθ, hS₁]; linarith) (fun _ => q₁) (σ := 2 * Θ) (by linarith) (by rw [hS₁]; linarith) height_bound_scaled_monomial hRS
    hRK h_mem_2232 Y.rat
  have eval2_smul_of_is_homogeneous := FiniteIndexData.cartier_image_smul h_loc_2028 10 (by rw [hlo_156, hS₁]; linarith) hRK h_le_6526 h_loc_14297
  unfold box_siegel_family
  refine cartier_image_condition_mono eval2_smul_of_is_homogeneous ?_ ?_ ?_
  · have integral_polynomial_hypothesis_of_aux_conditions : Θ ^ (5 : ℝ) = Θ ^ 5 := by exact_mod_cast Real.rpow_natCast Θ 5
    rw [hlo_156, integral_polynomial_hypothesis_of_aux_conditions]; linarith
  · have h_le_5624 : sc.T ^ 9 ≤ sc.T ^ c := hme_102 9 (by omega)
    have h_le_341 : 0 ≤ sc.T ^ 7 := by positivity
    have field_condition_of_matrix_valuation : sc.T ^ 9 = sc.T ^ 7 * sc.T ^ 2 := by ring
    have h_loc_24240 : (10 : ℝ) ^ 20 * sc.T ^ 7 ≤ sc.T ^ 7 * sc.T ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left polynomial_relation_iff h_le_341
    rw [hlo_156]; linarith
  · rw [hlo_156, hθ, prime_measure_eq_3]
    linarith

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3
