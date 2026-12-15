module

public import P.TranscendentalSecondCoordinate_M31256
public import P.TransferNonneg_M51599

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.AverageEstimates
open MetricCone Finset

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.paired_integrals_eq_diagonal = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev scaled_pair_sum (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  indexed_filtration_subspace ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem pair_sum_translation_formula (h : Function.Injective (ν ∘ σ)) (s : K) :
    paired_integral_term hM ν ϑ r z σ s = (ϑ • (transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)).represents_ultralimit_scalar_action (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem paired_integral_eq_zero (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : paired_integral_term hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem scaled_pair_sum_coefficient_bound (h : Function.Injective (ν ∘ σ)) : weighted_moment hM ν ϑ r z σ = ϑ ^ 2 * (transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).coefficient_bound_of_algebraic_independence :=
  dite_eq_left h
omit [Fintype ι] in
theorem term_eq_zero_of_not_injective_1 (h : ¬ Function.Injective (ν ∘ σ)) : weighted_moment hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem finite_fiber_scaled_pair (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    matrix_family_bilinear_form u (paired_integral_term hM ν ϑ r z σ s) = -(r * ϑ) * u.mul_volume_ball_le_lintegral_of_circle_average + ϑ * matrix_family_bilinear_form u ((transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)) := by
  rw [pair_sum_translation_formula hM h, Mri_100.pairing_translate_right, matrix_family_bilinear_form_smul_right, add_comm]

omit [Fintype ι] in
theorem projection_action_eq_scaled_sum (h : Function.Injective (ν ∘ σ)) (s : K) :
    (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average = -(r * ϑ) + ϑ * ∑ v, val (scaled_pair_sum ϑ r z σ v) := by
  have : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  rw [pair_sum_translation_formula hM h, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, action_eq_sum_valuations, this, mul_one, add_comm]

omit [Fintype ι] in
theorem paired_term_recursion (h : Function.Injective (ν ∘ σ)) (s : K) : isi_100 (paired_integral_term hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average +
      ϑ * (-(r * ϑ) * ∑ v, val (scaled_pair_sum ϑ r z σ v) + ϑ * isi_100 ((transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)) ^ 2) := by
  rw [← pairing_self_eq_norm_sq, finite_fiber_scaled_pair hM h, matrix_family_pairing_comm, finite_fiber_scaled_pair hM h, action_eq_sum_valuations, pairing_self_eq_norm_sq]

omit [Fintype ι] in
theorem paired_integral_filtration_level_1 (σ : Fin (2 * r) → ι) (s : K) : filtration_level_condition (paired_integral_term hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [paired_integral_eq_zero hM h]
    exact zero_mem_filtration_zero (by positivity)
  rw [pair_sum_translation_formula hM h]
  rcases eq_or_ne ϑ 0 with rfl | theta_pos_1
  · simpa [MetricCone.zero_smul'] using zero_mem_filtration_zero (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Mri_100.shift_step, Mri_100.smul_step_bounds theta_pos_1, sub_self, zero_div, fiber_step_zero]
  · rw [Mri_100.shift_step, Mri_100.smul_step_bounds theta_pos_1, fiber_step_eq_bot]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem paired_integral_term_le (σ : Fin (2 * r) → ι) (s : K) : isi_100 (paired_integral_term hM ν ϑ r z σ s) ≤ r * ϑ :=
  height_le_of_filtration hM (by positivity) (paired_integral_filtration_level_1 hM σ s)

omit [Fintype ι] in
theorem paired_integral_scaled_sum (h : Function.Injective (ν ∘ σ)) (s : K) :
    isi_100 (paired_integral_term hM ν ϑ r z σ s) ^ 2 + weighted_moment hM ν ϑ r z σ ≤ -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average +
      ϑ * ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (fiber_filtration_coordinate hM h (scaled_pair_sum ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [paired_term_recursion hM h, scaled_pair_sum_coefficient_bound hM h, finite_fiber_scaled_pair hM h, Mri_100.residual_total_eq_val, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem paired_integral_update_distance (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (paired_integral_term hM ν ϑ r z (Function.update σ v i) s) (paired_integral_term hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [pair_sum_translation_formula hM h, pair_sum_translation_formula hM h', Mri_100.dist_scalar_action_1, MetricCone.dist_smul_smul_1, mul_comm]
  refine mul_le_mul_of_nonneg_right (fiber_distance_le_two hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [scaled_pair_sum, Function.update_of_ne hw]

open Classical in
def reduction_of_canonical_height_hypotheses (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem paired_integral_update_bound (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) (paired_integral_term hM ν ϑ r z (Function.update σ v i) s) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) (paired_integral_term hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * reduction_of_canonical_height_hypotheses ν (Function.update σ v i) + r * ϑ * reduction_of_canonical_height_hypotheses ν σ := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((abs_bilinear_form_le hm U _).trans (paired_integral_term_le hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((abs_bilinear_form_le hm U _).trans
    (paired_integral_term_le hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [reduction_of_canonical_height_hypotheses, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (pairing_sub_le_dist_mul_norm _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (integral_bound_le_one hm U)).trans
      (paired_integral_update_distance hM v i h h' s))
  · rw [paired_integral_eq_zero hM h', bilinear_form_zero_right]; linarith
  · rw [paired_integral_eq_zero hM h, bilinear_form_zero_right]; linarith
  · rw [paired_integral_eq_zero hM h, paired_integral_eq_zero hM h', bilinear_form_zero_right]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expected_reduction_le (hν : IntegralZeroSetBounds ν π) : (𝔼 σ : Fin (2 * r) → ι, reduction_of_canonical_height_hypotheses ν σ) ≤ 2 * r ^ 2 * π := by
  refine (collision_probability_le hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem paired_term_filtration_bound (hν : IntegralZeroSetBounds ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z (Function.update σ v i) (ν i)) -
        matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * reduction_of_canonical_height_hypotheses ν (Function.update σ v i) + r * ϑ * reduction_of_canonical_height_hypotheses ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => paired_integral_update_bound hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_update_eq_expect_1 (reduction_of_canonical_height_hypotheses ν) v] at step
  rw [expect_sub_distrib, ← expect_update_eq_expect_1 _ v]
  simp only [scaled_pair_sum, Function.update_self]
  have := mul_le_mul_of_nonneg_left (expected_reduction_le (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def exists_large_parameter_threshold (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  isi_100 (paired_integral_term hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i))) + weighted_moment hM ν ϑ r z σ

omit [Nonempty ι] in
theorem term_eq_zero_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : exists_large_parameter_threshold hM ν ϑ r z σ = 0 := by
  simp [exists_large_parameter_threshold, paired_integral_eq_zero hM h, term_eq_zero_of_not_injective_1 hM h, bilinear_form_zero_right, prime_local_map_zero]

theorem bilinear_average_difference (theta_pos_1 : 0 < ϑ) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    exists_large_parameter_threshold hM ν ϑ r z σ ≤ ϑ * ∑ v, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [term_eq_zero_of_not_injective hM h, paired_integral_eq_zero hM h, bilinear_form_zero_right]
  have key := paired_integral_scaled_sum hM (ϑ := ϑ) (z := z) h 0
  have relation_term_weight : ∀ i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ 0).mul_volume_ball_le_lintegral_of_circle_average +
      ϑ * ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i)) := fun i => by
    rw [residual_linear_form_bound theta_pos_1 (hz i), projection_action_eq_scaled_sum hM h, projection_action_eq_scaled_sum hM h]
    rfl
  simp only [exists_large_parameter_threshold, relation_term_weight, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem expectation_error_le (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, exists_large_parameter_threshold hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => bilinear_average_difference hM theta_pos_1 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => paired_term_filtration_bound hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end Ari_102.PrimeLocalAnalysis.AverageEstimates
