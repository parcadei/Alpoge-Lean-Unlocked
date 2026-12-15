module
public import P.NumberFieldCoordinateConditions_M14197
public import P.EventualResidueModelComparison_M40144
public import P.FactorialUnitMatrixBound_M65194
public import P.RationalScaleSumEstimate_M05123
public import P.IsRatSmul_M96174
public import P.IntegralBoundLeOne_M09622
public import P.PrimeWeightBoundOfUniformEstimate_M26905
public import P.FinitePointModificationCongr_M12300

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.NonnegativeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private lemma weighted_sequence_term_le {S g : ℝ} {om : ℕ → ℝ} (hg : g ≤ 1) (hom : ∀ i, om i ≤ S - 1) (i : ℕ) :
    RealMeasure_1.weighted_sequence_term g om i ≤ S := by
  unfold RealMeasure_1.weighted_sequence_term
  split_ifs with h
  · have := hom 0
    have : max g 0 ≤ 1 := max_le hg zero_le_one
    linarith
  · have := hom (i - 1)
    linarith

private lemma measurable_function_adjusted_bound {γ : ℝ → ℝ} {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (h_le_3720 : Measurable γ)
    (hom : ∀ m, Measurable (om m)) (i : ℕ) : Measurable (function_adjusted_bound γ e om i) := by
  unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound RealMeasure_1.weighted_sequence_term
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  split_ifs with h
  · exact ((((((hc 0).add (h_le_3720.max measurable_const)).add (hc i)).div_const 2).sub_const e).max
      measurable_const).real_toNNReal
  · exact (((((hc (i - 1)).add (hc i)).div_const 2).sub_const e).max measurable_const).real_toNNReal

private lemma measurable_adjusted_scale_bound {e : ℝ} {om : ℕ → ℝ → ℝ≥0} (hom : ∀ m, Measurable (om m)) (i : ℕ) :
    Measurable (adjusted_scale_bound e om i) := by
  unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
  have hc : ∀ j, Measurable fun μ => ((om j μ : ℝ≥0) : ℝ) := fun j => (hom j).coe_nnreal_real
  exact (((((hc i).add (hc (i + 1))).div_const 2).sub_const e).max measurable_const).real_toNNReal

theorem measurable_weight_estimate_1 {ω : indexed_polynomial_family_parameter_condition} {S : ℝ} {n : ℕ} {V : Fin 2 → characteristic_locus → ℤ} {γ : ℝ → ℝ} {e : ℝ} {i₀ : ℕ}
    {om : ℕ → ℝ → ℝ≥0} (h_le_3720 : Measurable γ) (hγ : ∀ μ, γ μ ≤ 1) (he₀ : 0 ≤ e) (hi₀ : i₀ + 1 ≤ n)
    (hom : nonnegative_function_family_bound i₀ om) (h_lt_1047 : ∀ i μ, (om i μ : ℝ) ≤ S - 1) (ht : SublatticeShiftAndTailConditions ω S n (fun _ => ![om, om]) V) :
    SublatticeShiftAndTailConditions ω S n (fun _ => ![function_adjusted_bound γ e om, adjusted_scale_bound e om]) V := by
  obtain ⟨hmeas, -, hanti, house_zero_2⟩ := hom
  have hS1 : 1 ≤ S := by have := h_lt_1047 0 0; have := (om 0 0).2; linarith
  have h_le_8419 : ∀ i μ, (function_adjusted_bound γ e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := weighted_sequence_term_le (om := fun j => (om j μ : ℝ)) (hγ μ) (fun j => h_lt_1047 j μ) i
    have h2 := h_lt_1047 i μ
    linarith
  have h_loc_16465 : ∀ i μ, (adjusted_scale_bound e om i μ : ℝ) ≤ S := by
    intro i μ
    unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
    rw [Real.coe_toNNReal _ (le_max_right _ _)]
    refine max_le ?_ (by linarith)
    have h1 := h_lt_1047 i μ
    have h2 := h_lt_1047 (i + 1) μ
    linarith
  have hX : nonnegative_function_family_bound n (function_adjusted_bound γ e om) := by
    refine ⟨measurable_function_adjusted_bound h_le_3720 hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_le_8419 m μ
    · unfold function_adjusted_bound RealMeasure_1.function_adjusted_bound
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have hp : RealMeasure_1.weighted_sequence_term (γ μ) (fun j => (om j μ : ℝ)) (m + 1) = om m μ := by
        simp [RealMeasure_1.weighted_sequence_term]
      rw [hp]
      have h1 : (om (m + 1) μ : ℝ) ≤ RealMeasure_1.weighted_sequence_term (γ μ) (fun j => (om j μ : ℝ)) m := by
        unfold RealMeasure_1.weighted_sequence_term
        split_ifs with h0
        · subst h0
          have := hanti 0 μ
          have : (0 : ℝ) ≤ max (γ μ) 0 := le_max_right _ _
          push_cast at *
          linarith [(NNReal.coe_le_coe.mpr (hanti 0 μ))]
        · have h3 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
          have a1 := NNReal.coe_le_coe.mpr (hanti m μ)
          have a2 := NNReal.coe_le_coe.mpr (hanti (m - 1) μ)
          rw [h3] at a2
          simp only at *
          linarith
      linarith
    · funext μ
      have hm0 : m ≠ 0 := by omega
      have map_zeta_ratio_inv_action := house_zero_2 m (by omega)
      have determinant_product_equations_of_fintype := house_zero_2 (m - 1) (by omega)
      simp [function_adjusted_bound, RealMeasure_1.function_adjusted_bound, RealMeasure_1.weighted_sequence_term, hm0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, he₀]
  have hY : nonnegative_function_family_bound n (adjusted_scale_bound e om) := by
    refine ⟨measurable_adjusted_scale_bound hmeas, ⟨S.toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]
      exact h_loc_16465 m μ
    · unfold adjusted_scale_bound RealMeasure_1.adjusted_scale_bound
      refine Real.toNNReal_le_toNNReal (max_le_max ?_ le_rfl)
      have a1 := NNReal.coe_le_coe.mpr (hanti (m + 1) μ)
      have a2 := NNReal.coe_le_coe.mpr (hanti m μ)
      linarith
    · funext μ
      have map_zeta_ratio_inv_action := house_zero_2 m (by omega)
      have determinant_product_equations_of_fintype := house_zero_2 (m + 1) (by omega)
      simp [adjusted_scale_bound, RealMeasure_1.adjusted_scale_bound, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, he₀]
  obtain ⟨hloc, hcard, hP⟩ := ht
  refine ⟨hloc, hcard, fun P h_loc_14536 => ?_⟩
  obtain ⟨-, -, hn, hE⟩ := hP P h_loc_14536
  refine ⟨fun α => ?_, fun α m μ => ?_, hn, hE⟩
  · fin_cases α
    · exact hX
    · exact hY
  · fin_cases α
    · exact h_le_8419 m μ
    · exact h_loc_16465 m μ



theorem finite_scale_measure_estimate {S G σ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_le_7296 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) :
    40 * σ * (1 + Real.log (σ * G ^ 2)) + 4 ≤ 200 * S ^ 2 := by
  have h_le_6533 : 0 < σ := by linarith
  have hne_106 : 0 < G := by linarith
  have hl : Real.log (σ * G ^ 2) = Real.log σ + 2 * Real.log G := by
    rw [Real.log_mul h_le_6533.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have hls : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos h_le_6533
  have h_le_7738 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_le_1477 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h1 : 1 + Real.log (σ * G ^ 2) ≤ 1 + 3 * S := by rw [hl]; linarith
  have h2 : 0 ≤ 1 + Real.log (σ * G ^ 2) := by rw [hl]; linarith
  have h3 : 40 * σ * (1 + Real.log (σ * G ^ 2)) ≤ 40 * S * (1 + 3 * S) :=
    mul_le_mul (by linarith) h1 h2 (by linarith)
  nlinarith

theorem scale_parameter_bound {S G σ lam ρ₀ : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (h_le_7296 : Real.log G ≤ S) (hσ : 1 ≤ σ)
    (h_loc_10511 : σ ≤ S) (homogeneous_pred : 1 ≤ lam) (h_loc_5706 : lam ≤ G) (h_le_7006 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G +
      80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have h_le_7738 : 0 ≤ Real.log G := Real.log_nonneg hG
  have h_lt_325 : 0 ≤ Real.log (48 * lam * ρ₀) := Real.log_nonneg (by nlinarith)
  have hL : Real.log (48 * lam * ρ₀) ≤ 47 + S + 200 * S ^ 2 := by
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have a1 : Real.log 48 ≤ 48 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have a2 : Real.log lam ≤ Real.log G := Real.log_le_log (by linarith) h_loc_5706
    have a3 : Real.log ρ₀ ≤ ρ₀ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
    have : S ^ 3 = S * S ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  have hS1 : 100 * S ≤ S ^ 2 := by nlinarith
  have root_relations : 1 ≤ S ^ 3 := by nlinarith
  have hA : S ^ 3 + ρ₀ + 1 ≤ 4 * S ^ 3 := by nlinarith
  have hC : S ^ 3 + 8 * ρ₀ ≤ 17 * S ^ 3 := by nlinarith
  have hL' : Real.log (48 * lam * ρ₀) ≤ 202 * S ^ 2 := by nlinarith
  have t2 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * (4 * S ^ 3) * S :=
    mul_le_mul (by linarith) h_le_7296 h_le_7738 (by positivity)
  have matrix_submodule_bound_combined : 80 * (S ^ 3 + 8 * ρ₀) * Real.log (48 * lam * ρ₀) ≤ 80 * (17 * S ^ 3) * (202 * S ^ 2) :=
    mul_le_mul (by linarith) hL' h_lt_325 (by positivity)
  have integral_polynomial_data_1 : S ^ 4 ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_le_8400 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_loc_10886 : (10 ^ 6 : ℝ) ≤ S ^ 25 := by
    calc (10 ^ 6 : ℝ) ≤ 100 ^ 25 := by norm_num
      _ ≤ S ^ 25 := pow_le_pow_left₀ (by norm_num) hS 25
  have h_le_6153 : S ^ 30 = S ^ 5 * S ^ 25 := by ring
  have h5 : 0 ≤ S ^ 5 := by positivity
  have key : 10 ^ 6 * S ^ 5 ≤ S ^ 30 := by
    rw [h_le_6153, mul_comm (10 ^ 6 : ℝ)]
    exact mul_le_mul_of_nonneg_left h_loc_10886 h5
  have e2 : 4 * 10 ^ 4 * (4 * S ^ 3) * S = 160000 * S ^ 4 := by ring
  have spe_100 : 80 * (17 * S ^ 3) * (202 * S ^ 2) = 274720 * S ^ 5 := by ring
  nlinarith



private lemma scale_sqrt_card_bounds {S : ℝ} (hS : 100 ≤ S) :
    100 * S ≤ S ^ 2 ∧ 100 * S ^ 2 ≤ S ^ 3 ∧ 100 * S ^ 3 ≤ S ^ 4 ∧ 4 * 10 ^ 4 * S ^ 5 ≤ S ^ 10 := by
  have hS0 : 0 ≤ S := by linarith
  have e2 : S ^ 2 = S * S := by ring
  have spe_100 : S ^ 3 = S * S ^ 2 := by ring
  have finite_prime_condition_of_max_valuation_diff : S ^ 4 = S * S ^ 3 := by ring
  have frame_sub_ne_zero : S ^ 10 = S ^ 5 * S ^ 5 := by ring
  have polynomial_field_data : (100 : ℝ) ^ 5 ≤ S ^ 5 := pow_le_pow_left₀ (by norm_num) hS 5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact mul_le_mul_of_nonneg_right hS hS0
  · rw [spe_100]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [finite_prime_condition_of_max_valuation_diff]; exact mul_le_mul_of_nonneg_right hS (by positivity)
  · rw [frame_sub_ne_zero]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem logarithmic_parameter_bound_1 {S G σ t₀ lam k ρ₀ B : ℝ} {Hn : ℕ} (hS : 100 ≤ S) (h_loc_22808 : S ^ 50 ≤ G)
    (h_le_7296 : Real.log G ≤ S) (hσ : 1 ≤ σ) (h_loc_10511 : σ ≤ S) (h_le_6175 : Real.log Hn ≤ S) (hk : 0 ≤ k) (h_loc_213 : k ≤ G)
    (ht₀ : 1 ≤ t₀) (prime_condition_of_integral_matrix : k * t₀ = lam) (h_loc_5706 : lam ≤ G) (h_le_858 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) (hB₀ : 0 ≤ B)
    (hB : B ≤ G) :
    100 ≤ G ^ 3 ∧ 1 / G ^ 3 ≤ S⁻¹ ^ 10 ∧ S⁻¹ ^ 10 ≤ 1 ∧ Real.log Hn ≤ G ^ 3 ∧
      k * (t₀ * (S ^ 3 + ρ₀) + 3) ≤ G ^ 3 ∧
      lam * (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G) ≤ G ^ 3 := by
  obtain ⟨p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, h_loc_2733⟩ := scale_sqrt_card_bounds hS
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_5725 : S ^ 10 ≤ G := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) h_loc_22808
  have h_le_6501 : S ^ 4 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have h_le_21 : G ≤ G ^ 3 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have differential_eq : 100 * G ≤ G ^ 2 := by
    have e : G ^ 2 = G * G := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) hne_106.le
  have h_loc_4413 : G ^ 3 = G * G ^ 2 := by ring
  have h_le_7740 : 0 ≤ Real.log G := Real.log_nonneg continuous_matrix_eq
  have hX : S ^ 3 + ρ₀ + 3 ≤ S ^ 4 := by linarith
  refine ⟨by linarith, ?_, ?_, by linarith, ?_, ?_⟩
  · rw [inv_pow, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hS1)
  · have h1 : k * (t₀ * (S ^ 3 + ρ₀) + 3) = lam * (S ^ 3 + ρ₀) + 3 * k := by rw [← prime_condition_of_integral_matrix]; ring
    rw [h1, h_loc_4413]
    have h2 : lam * (S ^ 3 + ρ₀) ≤ G * (S ^ 3 + ρ₀) :=
      mul_le_mul_of_nonneg_right h_loc_5706 (by positivity)
    have h3 : G * (S ^ 3 + ρ₀ + 3) ≤ G * G ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) hne_106.le
    have h4 : G * (S ^ 3 + ρ₀ + 3) = G * (S ^ 3 + ρ₀) + 3 * G := by ring
    linarith
  · have h1 : 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ 4 * 10 ^ 4 * S ^ 4 * S :=
      mul_le_mul (by linarith) h_le_7296 h_le_7740 (by positivity)
    have integral_polynomial_hypothesis_of_aux_conditions : 4 * 10 ^ 4 * S ^ 4 * S = 4 * 10 ^ 4 * S ^ 5 := by ring
    have hB' : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G ≤ G ^ 2 := by
      linarith
    have h_le_288 : 0 ≤ B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (S ^ 3 + ρ₀ + 1) * Real.log G := by positivity
    rw [h_loc_4413]
    exact mul_le_mul h_loc_5706 hB' h_le_288 hne_106.le



theorem matrix_parameter_growth_bound {S G o t₀ lam k ρ₀ : ℝ} (hS : 100 ≤ S) (h_loc_22808 : S ^ 50 ≤ G) (ho : o ≤ S⁻¹ ^ 8)
    (ht₀ : S ^ 4 ≤ t₀) (h_arg_7213 : t₀ ≤ lam) (hk : 0 ≤ k) (h_loc_213 : k ≤ G) (h_loc_301 : 4 ≤ ρ₀) (hρ : ρ₀ ≤ 200 * S ^ 2) :
    (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ 1 / S ∧ 2 * k * G⁻¹ ^ 2 + S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 ∧
      4 * G⁻¹ ^ 2 + 2 / t₀ + lam⁻¹ * S⁻¹ ^ 10 ≤ S⁻¹ ^ 2 ∧ S ^ 3 + ρ₀ + 5 ≤ S ^ 7 := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  set x : ℝ := S⁻¹ with h_arg_1444
  have hx0 : 0 < x := inv_pos.mpr hS0
  have hx : x ≤ 1 / 100 := by
    rw [h_arg_1444, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hS
  have h_le_2334 : S * x = 1 := by rw [h_arg_1444]; field_simp
  have h_lt_867 : 0 < S ^ 50 := by positivity
  have hne_106 : 0 < G := lt_of_lt_of_le h_lt_867 h_loc_22808
  have h_ne_zero_631 : G⁻¹ ≤ x ^ 50 := by
    rw [h_arg_1444, inv_pow]
    exact inv_anti₀ h_lt_867 h_loc_22808
  have h_ne_zero_590 : 0 ≤ G⁻¹ := inv_nonneg.mpr hne_106.le
  have integral_polynomial_data_1 : 0 < S ^ 4 := by positivity
  have exc_101 : 0 < t₀ := lt_of_lt_of_le integral_polynomial_data_1 ht₀
  have hti : t₀⁻¹ ≤ x ^ 4 := by
    rw [h_arg_1444, inv_pow]
    exact inv_anti₀ integral_polynomial_data_1 ht₀
  have hli : lam⁻¹ ≤ x ^ 4 := (inv_anti₀ exc_101 h_arg_7213).trans hti
  have h_linIndep_47 : 0 ≤ lam⁻¹ := inv_nonneg.mpr (exc_101.trans_le h_arg_7213).le
  have h_loc_2888 : S ^ 3 + 201 * S ^ 2 + 6 ≤ S ^ 7 := by
    have h3 : S ^ 3 * 100 ≤ S ^ 3 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h2 : S ^ 2 * 100 ≤ S ^ 2 * S := by
      apply mul_le_mul_of_nonneg_left hS (by positivity)
    have h4 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have abv_100 : (6 : ℝ) ≤ S ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK0 : 0 ≤ 1 + (S ^ 3 + ρ₀ + 5 + S ^ 2) := by positivity
    have h1 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * o ≤ (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 :=
      mul_le_mul_of_nonneg_left ho hK0
    have h2 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) ≤ S ^ 7 := by linarith
    have h3 : (1 + (S ^ 3 + ρ₀ + 5 + S ^ 2)) * x ^ 8 ≤ S ^ 7 * x ^ 8 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : S ^ 7 * x ^ 8 = x := by
      have : S ^ 7 * x ^ 8 = (S * x) ^ 7 * x := by ring
      rw [this, h_le_2334]; ring
    rw [one_div]
    linarith
  · have h1 : 2 * k * G⁻¹ ^ 2 ≤ 2 * G⁻¹ := by
      have h_le_4859 : k * G⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hne_106]; exact h_loc_213
      have h5 : (k * G⁻¹) * G⁻¹ ≤ 1 * G⁻¹ := mul_le_mul_of_nonneg_right h_le_4859 h_ne_zero_590
      calc 2 * k * G⁻¹ ^ 2 = 2 * ((k * G⁻¹) * G⁻¹) := by ring
        _ ≤ 2 * (1 * G⁻¹) := by linarith
        _ = 2 * G⁻¹ := by ring
    have h2 : 2 * G⁻¹ ≤ 2 * x ^ 50 := by linarith
    have h3 : 2 * x ^ 50 + x ^ 10 ≤ x ^ 9 := by
      have billion_le_parameter : 0 < x ^ 9 := by positivity
      have hlo_139 : x ^ 40 ≤ 1 := pow_le_one₀ hx0.le (by linarith)
      have h_loc_10309 : x ^ 41 ≤ x := by
        calc x ^ 41 = x * x ^ 40 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left hlo_139 hx0.le
          _ = x := by ring
      have hs : 2 * x ^ 41 + x ≤ 1 := by linarith
      calc 2 * x ^ 50 + x ^ 10 = x ^ 9 * (2 * x ^ 41 + x) := by ring
        _ ≤ x ^ 9 * 1 := mul_le_mul_of_nonneg_left hs billion_le_parameter.le
        _ = x ^ 9 := by ring
    linarith
  · have h1 : 4 * G⁻¹ ^ 2 ≤ 4 * x ^ 100 := by
      have : G⁻¹ ^ 2 ≤ (x ^ 50) ^ 2 := pow_le_pow_left₀ h_ne_zero_590 h_ne_zero_631 2
      rw [← pow_mul] at this
      linarith
    have h2 : 2 / t₀ ≤ 2 * x ^ 4 := by
      rw [div_eq_mul_inv]; linarith
    have h3 : lam⁻¹ * x ^ 10 ≤ x ^ 14 := by
      have : lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := mul_le_mul_of_nonneg_right hli (by positivity)
      calc lam⁻¹ * x ^ 10 ≤ x ^ 4 * x ^ 10 := this
        _ = x ^ 14 := by ring
    have h4 : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 ≤ x ^ 2 := by
      have hx2 : 0 < x ^ 2 := by positivity
      have a1 : x ^ 98 ≤ x := by
        calc x ^ 98 = x * x ^ 97 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have a2 : x ^ 12 ≤ x := by
        calc x ^ 12 = x * x ^ 11 := by ring
          _ ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx0.le (by linarith)) hx0.le
          _ = x := by ring
      have e : 4 * x ^ 100 + 2 * x ^ 4 + x ^ 14 = x ^ 2 * (4 * x ^ 98 + 2 * x ^ 2 + x ^ 12) := by ring
      rw [e]
      have : 4 * x ^ 98 + 2 * x ^ 2 + x ^ 12 ≤ 1 := by nlinarith
      nlinarith
    linarith
  · nlinarith


end com_125.NonnegativeMeasure
