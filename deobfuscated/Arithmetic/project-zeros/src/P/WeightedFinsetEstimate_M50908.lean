module

public import P.ProjectivePointDetNeZero_M24947
import P.ExistsCommonNumberField_M18710

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone AverageEstimates
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.paired_integrals_eq_diagonal = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem integral_bound_nonneg (σ) : 0 ≤ weighted_moment hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [scaled_pair_sum_coefficient_bound hM h]; exact mul_nonneg (sq_nonneg _) (fixed_pair_coefficient_bound_nonneg _)
  · rw [term_eq_zero_of_not_injective_1 hM h]
omit [Nonempty ι] in
theorem paired_integral_filtration_level (σ s) : filtration_level_condition (paired_integral_term hM ν ϑ r z σ s) (r * ϑ) := paired_integral_filtration_level_1 hM σ s
omit [Nonempty ι] in
theorem paired_integral_norm_independent (σ s s') : isi_100 (paired_integral_term hM ν ϑ r z σ s) = isi_100 (paired_integral_term hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 ?_
    rw [paired_term_recursion hM h, paired_term_recursion hM h, projection_action_eq_scaled_sum hM h, projection_action_eq_scaled_sum hM h, measure_constant_norm_bound,
      measure_constant_norm_bound]
  · rw [paired_integral_eq_zero hM h, paired_integral_eq_zero hM h]
omit [Nonempty ι] in
theorem paired_integral_pairing_eq (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : scale_radius_condition z₀ ϑ (r * ϑ))
    (hu : ∀ i a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((z i).step a)) u = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z₀.step a)) u) (s : K) :
    matrix_family_bilinear_form z₀ u ≤ matrix_family_bilinear_form (paired_integral_term hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      matrix_family_bilinear_form ((transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (weighted_atlas_transform.localized_indicator_weight_sub_eq (weighted_transform_data_1 (ν ∘ σ) h (scaled_pair_sum ϑ r z σ)) (s, 1) (one_point_factor_ne_zero s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [residual_linear_form_bound theta_pos_1 h₀ u, matrix_family_pairing_comm _ u, finite_fiber_scaled_pair hM h, matrix_family_pairing_comm u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem paired_integral_projection_eq (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : scale_radius_condition z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average = z₀.mul_volume_ball_le_lintegral_of_circle_average := by
  have filtered_prime_power_condition : val (⊤ : M.Sub Unit) = 1 := hM
  have e := residual_linear_form_bound theta_pos_1 h₀ (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤)
  simp only [Mri_100.bilinear_residual_eq_val_inf, inf_top_eq, Mri_100.residual_total_eq_val, filtered_prime_power_condition] at e
  rw [matrix_family_pairing_comm, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul] at e
  rw [projection_action_eq_scaled_sum hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem sum_sq_window_le {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem pow_finrank_mul_le_place_prod {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem scaled_error_le_of_pow_le (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := pow_finrank_mul_le_place_prod one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem paired_integral_second_moment (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (isi_100 (paired_integral_term hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i))) + weighted_moment hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expectation_error_le hM theta_pos_1 hν hz).trans (sum_sq_window_le (by norm_num) (transfer_nonneg hν) hπ)
theorem exists_nonnegative_mean_error (L : RankPreservingEvaluation M hM) (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) {ξ : Mri_100 L.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := transfer_nonneg hν
  obtain ⟨err, p, m, d⟩ := exists_error_with_mean_bound theta_pos_1 hν (scaled_error_le_of_pow_le hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (sum_sq_window_le (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : Fin_101.{0} K} (hN : N.paired_integrals_eq_diagonal = 1) (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)
omit [Infinite K] in
private theorem filtration_map_isometry (x y : M.F) :
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) = dist x y :=
  (Fin_101.isometry_cone_map φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem map_paired_integral_term (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : paired_integral_term hN ν ϑ r (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) σ s =
      Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s) := by
  rw [pair_sum_translation_formula hN h, pair_sum_translation_formula hM h, transcendental_second_coordinate,
    weighted_atlas_transform.finite_rank_multiplier_criterion φ hφ (weighted_transform_data_1 (ν ∘ σ) h (scaled_pair_sum ϑ r z σ)) _ rfl
      (fun v => (Mri_100.residual_map_apply _ _ _ _).symm), ← Fin_101.map_cone_smul]
  exact Mri_100.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem weighted_finset_estimate (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! eva_108
  have low : ∀ σ, 2 * B - 2 * B * reduction_of_canonical_height_hypotheses ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [reduction_of_canonical_height_hypotheses, h, (eva_108 σ h).le]
    · simp [reduction_of_canonical_height_hypotheses, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (expected_reduction_le (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (pow_finrank_mul_le_place_prod two_ne_zero (by norm_num) (transfer_nonneg hν) hπ)
    hB.le
  nlinarith
private theorem rank_preserving_integral_comparison (L : RankPreservingEvaluation M hM) (L' : RankPreservingEvaluation N hN) (theta_pos_1 : 0 < ϑ)
    (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ))
    (hz' : ∀ i, scale_radius_condition (Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) ϑ (r * ϑ)) {ξ : Mri_100 L.S} {coordinate_values : Mri_100 L'.S}
    (hξ : L.weighted_filtration_condition ν ϑ z ξ) (h_loc_11991 : L'.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) coordinate_values) (s : K) :
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (L'.eval_bind_1 s coordinate_values) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := exists_nonnegative_mean_error hM L theta_pos_1 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := exists_nonnegative_mean_error hN L' theta_pos_1 hν hπ hz' h_loc_11991
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := theta_pos_1
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := weighted_finset_estimate hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [map_paired_integral_term hM hN φ hφ theta_pos_1 hσ s] at a₂
  have exi_200 := dist_triangle (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ))
    (Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s)) (L'.eval_bind_1 s coordinate_values)
  rw [filtration_map_isometry, dist_comm (L.eval_bind_1 s ξ)] at exi_200
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine exi_200.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) -
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s)) (L'.eval_bind_1 s coordinate_values))]
end Compare
omit hM in
private theorem exists_weighted_filtration_lift {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM) (theta_pos_1 : (0 : ℝ) < ϑ)
    (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, filtration_level_condition (z i) R) {ξ : Mri_100 L.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ) :
    ∃ ζ, L.weighted_filtration_condition ν ϑ (fun i => (z i).modular_transition ϑ 0 theta_pos_1) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have h₂ := scaled_error_le_of_pow_le (transfer_nonneg hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.exists_integral_derivation_witness hν theta_pos_1 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ theta_pos_1.le]) _
    fun i => (scale_radius_modular_transition theta_pos_1 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.exists_eval_growth_lipschitz hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using Mri_100.dist_discretization_le theta_pos_1 (z i) (θ := 0)
theorem rank_one_measure_hom_comparison {N : Fin_101.{0} K} (hN : N.paired_integrals_eq_diagonal = 1) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (L : RankPreservingEvaluation M hM)
    (L' : RankPreservingEvaluation N hN) (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, filtration_level_condition (z i) R) {ξ : Mri_100 L.S}
    {coordinate_values : Mri_100 L'.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ)
    (h_loc_11991 : L'.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) coordinate_values) (s : K) :
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (L'.eval_bind_1 s coordinate_values) ≤ 9 * √r * ϑ := by
  have h_loc_5316 : (0 : ℝ) < ϑ := theta_pos_1
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) h_loc_5316
  have hR' : R ≤ r * ϑ := by linarith
  have h_loc_375 : ∀ x : M.F, filtration_level_condition x R → filtration_level_condition (Fin_101.map_mem_cone_of_maps_generators φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.app_top,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.app_bot⟩
  obtain ⟨ζ, hζ, h_arg_9595⟩ := exists_weighted_filtration_lift L h_loc_5316 hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', h_arg_6240⟩ := exists_weighted_filtration_lift L' h_loc_5316 hν hπ hR'
    (z := fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) (fun i => h_loc_375 _ (hz i)) h_loc_11991
  have c := rank_preserving_integral_comparison hM hN φ hφ L L' theta_pos_1 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => scale_radius_modular_transition h_loc_5316 (hz i) hR')
    (fun i => scale_radius_modular_transition h_loc_5316 (h_loc_375 _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ζ))
    (L'.eval_bind_1 s ζ') (L'.eval_bind_1 s coordinate_values)
  rw [filtration_map_isometry] at t
  have e₁ := (L.eval_bind_dist_le s ξ ζ).trans h_arg_9595
  have e₂ := (L'.eval_bind_dist_le s ζ' coordinate_values).trans ((dist_comm ζ' coordinate_values).trans_le h_arg_6240)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) h_loc_5316.le
  linarith
end Ari_102.PrimeLocalAnalysis
