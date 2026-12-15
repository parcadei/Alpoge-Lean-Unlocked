module

public import P.ProjectivePointDetNeZero_M24947
import P.ExistsCommonNumberField_M18710

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone AverageEstimates
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.paired_integrals_eq_diagonal = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem integral_bound_nonneg (σ) : 0 ≤ weighted_moment hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [scaled_pair_sum_coefficient_bound hM h]
    exact mul_nonneg (sq_nonneg _) (fixed_pair_coefficient_bound_nonneg _)
  · rw [term_eq_zero_of_not_injective_1 hM h]
omit [Nonempty ι] in
theorem paired_integral_filtration_level (σ s) : filtration_level_condition (paired_integral_term hM ν ϑ r z σ s) (r * ϑ) := paired_integral_filtration_level_1 hM σ s
omit [Nonempty ι] in
theorem paired_integral_norm_independent (σ s s') : isi_100 (paired_integral_term hM ν ϑ r z σ s) = isi_100 (paired_integral_term hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)]
    simp only [paired_term_recursion hM h, projection_action_eq_scaled_sum hM h, measure_constant_norm_bound]
  · rw [paired_integral_eq_zero hM h, paired_integral_eq_zero hM h]
omit [Nonempty ι] in
theorem paired_integral_pairing_eq (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : scale_radius_condition z₀ ϑ (r * ϑ)) (hu : ∀ i a, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((z i).step a)) u = matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z₀.step a)) u) (s : K) :
    matrix_family_bilinear_form z₀ u ≤ matrix_family_bilinear_form (paired_integral_term hM ν ϑ r z σ s) u := by
  have pos := weighted_atlas_transform.localized_indicator_weight_sub_eq (weighted_transform_data_1 _ h (scaled_pair_sum ϑ r z σ)) _ (one_point_factor_ne_zero s) u
  rw [residual_linear_form_bound theta_pos_1 h₀, matrix_family_pairing_comm (paired_integral_term hM ν ϑ r z σ s), finite_fiber_scaled_pair hM h, matrix_family_pairing_comm u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem paired_integral_projection_eq (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : scale_radius_condition z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average = z₀.mul_volume_ball_le_lintegral_of_circle_average := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have relation_term_weight := residual_linear_form_bound theta_pos_1 h₀ (Mri_100.const 1)
  simp only [Mri_100.average_const_1, matrix_family_pairing_comm _ (Mri_100.const 1), Mri_100.bilinear_form_const_left, Mri_100.residual_total_eq_val, hm, one_mul, mul_one] at relation_term_weight
  rw [projection_action_eq_scaled_sum hM h, relation_term_weight]
  simp only [scaled_pair_sum, indexed_filtration_subspace, hu]
  rfl

private theorem sum_sq_window_le {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem pow_finrank_mul_le_place_prod {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem paired_integral_second_moment (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (isi_100 (paired_integral_term hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i))) + weighted_moment hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expectation_error_le hM theta_pos_1 hν hz).trans (sum_sq_window_le (by norm_num) (transfer_nonneg hν) hπ)
theorem exists_nonnegative_mean_error (L : RankPreservingEvaluation M hM) (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) {ξ : Mri_100 L.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := transfer_nonneg hν
  have hπ₁ := pow_finrank_mul_le_place_prod one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := exists_error_with_mean_bound theta_pos_1 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (sum_sq_window_le (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : Fin_101.{0} K} (hN : N.paired_integrals_eq_diagonal = 1) (φ : M.toint_102.Hom N.toint_102)
  (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A)

omit [Infinite K] in
private theorem filtration_map_isometry (x y : M.F) : dist (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) = dist x y :=
  Mri_100.dist_ultraproduct_transfer _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem map_paired_integral_term (theta_pos_1 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    paired_integral_term hN ν ϑ r (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) σ s = Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s) := by
  have hom := weighted_atlas_transform.finite_rank_multiplier_criterion φ hφ (weighted_transform_data_1 _ h (scaled_pair_sum ϑ r z σ))
    (weighted_transform_data_1 _ h (scaled_pair_sum ϑ r (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [pair_sum_translation_formula hN h, pair_sum_translation_formula hM h, hom]
    ext1
    funext a
    simp only [Fin_101.map_mem_cone_of_maps_generators, Mri_100.shift_step, Mri_100.smul_step_bounds theta_pos_1.ne', Mri_100.map_filtration_step]
  · ext1
    funext a
    change (Mri_100.algebraic_independent_of_adjoin_eq_top (φ.app Unit (scaled_pair_sum ϑ r z σ v))).step a = φ.app Unit ((Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)).step a)
    simp only [Mri_100.single_step_apply]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem weighted_finset_estimate (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := pow_finrank_mul_le_place_prod two_ne_zero (by norm_num) (transfer_nonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * reduction_of_canonical_height_hypotheses ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, reduction_of_canonical_height_hypotheses ν σ) ≤ 1 / 4 := (expected_reduction_le hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [reduction_of_canonical_height_hypotheses, h] using hσ⟩
  · simp only [reduction_of_canonical_height_hypotheses, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem rank_preserving_integral_comparison (L : RankPreservingEvaluation M hM) (L' : RankPreservingEvaluation N hN) (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ))
    (hz' : ∀ i, scale_radius_condition (Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) ϑ (r * ϑ)) {ξ : Mri_100 L.S} {coordinate_values : Mri_100 L'.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ)
    (h_loc_11991 : L'.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) coordinate_values) (s : K) :
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (L'.eval_bind_1 s coordinate_values) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := exists_nonnegative_mean_error hM L theta_pos_1 hν hπ hz hξ
  obtain ⟨e', h_arg_765, e₁', e₂'⟩ := exists_nonnegative_mean_error hN L' theta_pos_1 hν hπ hz' h_loc_11991
  obtain ⟨σ, h, hσ⟩ := weighted_finset_estimate hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (h_arg_765 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← filtration_map_isometry φ hφ] at h₁
  rw [map_paired_integral_term hM hN φ hφ theta_pos_1 h] at h₂
  refine (dist_triangle_left _ _ (Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s)) (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) -
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (paired_integral_term hM ν ϑ r z σ s)) (L'.eval_bind_1 s coordinate_values))]
end Compare

omit hM in
private theorem exists_weighted_filtration_lift {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM) (theta_pos_1 : (0 : ℝ) < ϑ) (hν : IntegralZeroSetBounds ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, filtration_level_condition (z i) R) {ξ : Mri_100 L.S}
    (hξ : L.weighted_filtration_condition ν ϑ z ξ) : ∃ ζ, L.weighted_filtration_condition ν ϑ (fun i => (z i).modular_transition ϑ 0 theta_pos_1) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have hπ₀ := transfer_nonneg hν
  have hπ₁ := pow_finrank_mul_le_place_prod one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exists_integral_derivation_witness hν theta_pos_1 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (scale_radius_modular_transition theta_pos_1 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.exists_eval_growth_lipschitz hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using Mri_100.dist_discretization_le (θ := 0) theta_pos_1 (z i)

theorem rank_one_measure_hom_comparison {N : Fin_101.{0} K} (hN : N.paired_integrals_eq_diagonal = 1) (φ : M.toint_102.Hom N.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := N) (φ.app Unit A) = Fin_101.eta_100 A) (L : RankPreservingEvaluation M hM) (L' : RankPreservingEvaluation N hN)
    (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, filtration_level_condition (z i) R) {ξ : Mri_100 L.S} {coordinate_values : Mri_100 L'.S} (hξ : L.weighted_filtration_condition ν ϑ z ξ)
    (h_loc_11991 : L'.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) coordinate_values) (s : K) :
    dist (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (L'.eval_bind_1 s coordinate_values) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := theta_pos_1
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, filtration_level_condition (Fin_101.map_mem_cone_of_maps_generators φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := exists_weighted_filtration_lift L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := exists_weighted_filtration_lift L' pos hν hπ hr' hz' h_loc_11991
  have relation_term_weight := rank_preserving_integral_comparison hM hN φ hφ L L' theta_pos_1 hν hπ (by exact_mod_cast hr₁)
    (fun i => scale_radius_modular_transition pos (hz i) hr') (fun i => scale_radius_modular_transition pos (hz' i) hr') hζ hζ' s
  have h₁ := (filtration_map_isometry φ hφ _ _).trans_le ((L.eval_bind_dist_le s ξ ζ).trans d)
  have h₂ := (L'.eval_bind_dist_le s coordinate_values ζ').trans d'
  have h₃ := dist_triangle4_right (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ξ)) (L'.eval_bind_1 s coordinate_values) (Fin_101.map_mem_cone_of_maps_generators φ hφ (L.eval_bind_1 s ζ)) (L'.eval_bind_1 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end Ari_102.PrimeLocalAnalysis
