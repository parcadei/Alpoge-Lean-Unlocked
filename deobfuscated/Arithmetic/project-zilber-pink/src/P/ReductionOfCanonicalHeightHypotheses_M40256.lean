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
    paired_integral_term hM ν ϑ r z σ s = (ϑ • (transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)).represents_ultralimit_scalar_action (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem paired_integral_eq_zero (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : paired_integral_term hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem scaled_pair_sum_coefficient_bound (h : Function.Injective (ν ∘ σ)) :
    weighted_moment hM ν ϑ r z σ = ϑ ^ 2 * (transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).coefficient_bound_of_algebraic_independence := dite_eq_left h

omit [Fintype ι] in
theorem term_eq_zero_of_not_injective_1 (h : ¬ Function.Injective (ν ∘ σ)) : weighted_moment hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem finite_fiber_scaled_pair (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    matrix_family_bilinear_form u (paired_integral_term hM ν ϑ r z σ s) =
      -(r * ϑ) * u.mul_volume_ball_le_lintegral_of_circle_average + ϑ * matrix_family_bilinear_form u ((transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)) := by
  rw [pair_sum_translation_formula hM h, Mri_100.pairing_translate_right, matrix_family_bilinear_form_smul_right]
  ring

omit [Fintype ι] in
theorem projection_action_eq_scaled_sum (h : Function.Injective (ν ∘ σ)) (s : K) :
    (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average = -(r * ϑ) + ϑ * ∑ v, val (scaled_pair_sum ϑ r z σ v) := by
  have m : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  rw [pair_sum_translation_formula hM h, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, action_eq_sum_valuations, m]
  ring

omit [Fintype ι] in
theorem paired_term_recursion (h : Function.Injective (ν ∘ σ)) (s : K) :
    isi_100 (paired_integral_term hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average +
        ϑ * (-(r * ϑ) * ∑ v, val (scaled_pair_sum ϑ r z σ v) +
          ϑ * isi_100 ((transcendental_second_coordinate hM h (scaled_pair_sum ϑ r z σ)).exi_113 (s, 1)) ^ 2) := by
  have m : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  rw [projection_action_eq_scaled_sum hM h, ← pairing_self_eq_norm_sq (paired_integral_term hM ν ϑ r z σ s), pair_sum_translation_formula hM h, Mri_100.pairing_translate_left,
    Mri_100.pairing_translate_right, pairing_self_eq_norm_sq, gauss_valuation_smul, Mri_100.first_moment_translate, Mri_100.residue_weight_eq_succ, action_eq_sum_valuations, m]
  ring

omit [Fintype ι] in
theorem paired_integral_filtration_level_1 (σ : Fin (2 * r) → ι) (s : K) : filtration_level_condition (paired_integral_term hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [pair_sum_translation_formula hM h]
    rcases eq_or_ne ϑ 0 with rfl | theta_pos_1
    · simpa using (zero_mem_filtration_zero le_rfl : filtration_level_condition (0 : M.F) 0)
    have h_loc_5316 : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 theta_pos_1)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [Mri_100.shift_step, sub_self, Mri_100.smul_step_bounds theta_pos_1, zero_div]
      exact fiber_step_zero hM h _ s
    · rw [Mri_100.shift_step, Mri_100.smul_step_bounds theta_pos_1]
      refine fiber_step_eq_bot hM h _ s ?_
      rw [lt_div_iff₀ h_loc_5316]
      push_cast
      linarith
  · rw [paired_integral_eq_zero hM h]
    exact zero_mem_filtration_zero (by positivity)

omit [Fintype ι] in
theorem paired_integral_term_le (σ : Fin (2 * r) → ι) (s : K) : isi_100 (paired_integral_term hM ν ϑ r z σ s) ≤ r * ϑ :=
  height_le_of_filtration hM (by positivity) (paired_integral_filtration_level_1 hM σ s)

omit [Fintype ι] in
theorem paired_integral_scaled_sum (h : Function.Injective (ν ∘ σ)) (s : K) :
    isi_100 (paired_integral_term hM ν ϑ r z σ s) ^ 2 + weighted_moment hM ν ϑ r z σ ≤
      -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ s).mul_volume_ball_le_lintegral_of_circle_average +
        ϑ * ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (fiber_filtration_coordinate hM h (scaled_pair_sum ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [paired_term_recursion hM h, scaled_pair_sum_coefficient_bound hM h, finite_fiber_scaled_pair hM h, Mri_100.residual_total_eq_val, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem paired_integral_update_distance (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (paired_integral_term hM ν ϑ r z (Function.update σ v i) s) (paired_integral_term hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := fiber_distance_le_two hM h' (scaled_pair_sum ϑ r z (Function.update σ v i)) h (scaled_pair_sum ϑ r z σ) v
    (fun w hw => by simp [scaled_pair_sum, Function.update_of_ne hw]) s
  rw [pair_sum_translation_formula hM h', pair_sum_translation_formula hM h, Mri_100.dist_scalar_action_1, MetricCone.dist_smul_smul]
  nlinarith [ϑ.2]

open Classical in
def reduction_of_canonical_height_hypotheses (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem paired_integral_update_bound (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) (paired_integral_term hM ν ϑ r z (Function.update σ v i) s) -
             matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) (paired_integral_term hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * reduction_of_canonical_height_hypotheses ν (Function.update σ v i) + r * ϑ * reduction_of_canonical_height_hypotheses ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → reduction_of_canonical_height_hypotheses ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → reduction_of_canonical_height_hypotheses ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((abs_bilinear_form_le (L := M.Sub Unit) hM U _).trans
    (paired_integral_term_le (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := pairing_mixed_sub_le (Mri_100.algebraic_independent_of_adjoin_eq_top U) (0 : M.F) (paired_integral_term hM ν ϑ r z (Function.update σ v i) s)
      (paired_integral_term hM ν ϑ r z σ s)
    have e := mul_le_mul (integral_bound_le_one (L := M.Sub Unit) hM U)
      (paired_integral_update_distance (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [bilinear_form_zero_left, bilinear_form_zero_left] at q
    change _ ≤ isi_100 (Mri_100.algebraic_independent_of_adjoin_eq_top U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [paired_integral_eq_zero hM h, bilinear_form_zero_right, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [paired_integral_eq_zero hM h', bilinear_form_zero_right, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [paired_integral_eq_zero hM h', paired_integral_eq_zero hM h, bilinear_form_zero_right, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expected_reduction_le (hν : IntegralZeroSetBounds ν π) : (𝔼 σ : Fin (2 * r) → ι, reduction_of_canonical_height_hypotheses ν σ) ≤ 2 * r ^ 2 * π := by
  refine (collision_probability_le hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem paired_term_filtration_bound (hν : IntegralZeroSetBounds ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := expect_update_eq_expect_1
    (fun σ => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v)))) v
  simp only [scaled_pair_sum, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    paired_integral_update_bound hM v i (indexed_filtration_subspace ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_update_eq_expect_1 (reduction_of_canonical_height_hypotheses ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (expected_reduction_le (r := r) hν) h0]

def exists_large_parameter_threshold (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  isi_100 (paired_integral_term hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i))) + weighted_moment hM ν ϑ r z σ

omit [Nonempty ι] in
theorem term_eq_zero_of_not_injective (h : ¬ Function.Injective (ν ∘ σ)) : exists_large_parameter_threshold hM ν ϑ r z σ = 0 := by
  simp [exists_large_parameter_threshold, paired_integral_eq_zero hM h, term_eq_zero_of_not_injective_1 hM h, prime_local_map_zero, bilinear_form_zero_right]

theorem bilinear_average_difference (theta_pos_1 : 0 < ϑ) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    exists_large_parameter_threshold hM ν ϑ r z σ ≤
      ϑ * ∑ v, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (paired_integral_term hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := paired_integral_scaled_sum (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, matrix_family_bilinear_form (z i) (paired_integral_term hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (paired_integral_term hM ν ϑ r z σ 0).mul_volume_ball_le_lintegral_of_circle_average +
          ϑ * ∑ v, 𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (paired_integral_term hM ν ϑ r z σ (ν i)) := by
      simp only [residual_linear_form_bound (NNReal.coe_pos.2 theta_pos_1) (hz _), projection_action_eq_scaled_sum hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [exists_large_parameter_threshold, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [term_eq_zero_of_not_injective hM h]
    simp [paired_integral_eq_zero hM h, bilinear_form_zero_right]

theorem expectation_error_le (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, exists_large_parameter_threshold hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => bilinear_average_difference hM theta_pos_1 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => paired_term_filtration_bound hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end Ari_102.PrimeLocalAnalysis.AverageEstimates
