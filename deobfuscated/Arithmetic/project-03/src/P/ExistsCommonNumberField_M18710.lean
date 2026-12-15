module

public import P.ReductionOfCanonicalHeightHypotheses_M40256

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.AverageEstimates
open MetricCone Finset

theorem interval_integral_le_lintegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)

theorem filtration_action_invariant (s : K) (ξ : Mri_100 L.S) : (L.eval_bind_1 s ξ).mul_volume_ball_le_lintegral_of_circle_average = ξ.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ ξ

theorem exists_common_number_field {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : Mri_100 L.S, (∀ s, L.eval_bind_1 s H = (transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ∧ L.filtration_mass H ≤ ENNReal.ofReal (transcendental_second_coordinate hM hc U).coefficient_bound_of_algebraic_independence ∧
      ∀ (ξ : Mri_100 L.S) (R : ℝ), 0 ≤ R → filtration_level_condition ξ R → L.filtration_mass ξ ≠ ∞ →
        ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (L.eval_bind_1 (c v) ξ) - (L.filtration_mass ξ).toReal ≤ matrix_family_bilinear_form ξ H := by
  obtain ⟨H, exi_115, con_105, exists_weighted_homogeneous_monic_relation⟩ := L.hn (weighted_transform_data_1 c hc U)
  have ev : ∀ s, L.eval_bind_1 s H = (transcendental_second_coordinate hM hc U).exi_113 (s, 1) := fun s => Mri_100.ext (funext (exi_115 s))
  refine ⟨H, ev, con_105, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, val (U v) := by rw [← filtration_action_invariant L 0, ev, action_eq_sum_valuations]
  have node : ∀ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (L.eval_bind_1 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) := fun v => by
    have := (L.filtration_level_eval_bind_iff (c v)).2 hξ
    rw [matrix_family_pairing_comm, Mri_100.pairing_eq_integral_add_boundary hR this.1 this.2, Mri_100.residual_total_eq_val]
  have bounded_integral_filtration := fun v => Mri_100.interval_integrable_step_pairing (L.eval_bind_1 (c v) ξ) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (-R) R
  have h_loc_20870 := Mri_100.interval_integrable_step_pairing ξ H (-R) R
  have bounded_integral_filtration_at_three : IntervalIntegrable (fun a => ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => bounded_integral_filtration v).congr fun a _ => by simp
  have key := interval_integral_le_lintegral (by linarith) (bounded_integral_filtration_at_three.sub h_loc_20870) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := exists_weighted_homogeneous_monic_relation U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [Mri_100.bilinear_residual_eq_val_inf, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub bounded_integral_filtration_at_three h_loc_20870, intervalIntegral.integral_finsetSum fun v _ => bounded_integral_filtration v] at key
  rw [Mri_100.pairing_eq_integral_add_boundary hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, RankPreservingEvaluation.filtration_mass]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : Mri_100 L.S}

def alternating_filtration_weight (L : RankPreservingEvaluation M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : Mri_100 L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average + ϑ * (∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (L.eval_bind_1 (ν (σ v)) ξ) - (L.filtration_mass ξ).toReal)

theorem sum_eq_weighted_filtration_value (theta_pos_1 : 0 < ϑ) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) (ξ : Mri_100 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, alternating_filtration_weight L ν ϑ r z ξ σ) = L.weighted_filtration_value ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (L.eval_bind_1 (ν (σ v)) ξ)) =
      𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ) := fun v =>
    expect_eval_eq_expect (fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ)) v
  have relation_term_weight : ∀ i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ) =
      -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average + ϑ * ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ) := fun i => by
    rw [residual_linear_form_bound theta_pos_1 (hz i), filtration_action_invariant]
    rfl
  simp only [alternating_filtration_weight, RankPreservingEvaluation.weighted_filtration_value, relation_term_weight, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem filtration_term_quadratic_bound (hξ : filtration_level_condition ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : alternating_filtration_weight L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have isi_100 := height_le_of_filtration L.iterate_growth_le h₀ hξ
  have mean := (abs_le.1 ((abs_projection_le_of_bounded L.iterate_growth_le ξ).trans isi_100)).1
  have valuation_monomial_lt_comparison := sum_le_card_nsmul univ (fun v => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (L.eval_bind_1 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((abs_bilinear_form_le hm _ _).trans ((L.integral_test_eval_bind _ ξ).trans_le isi_100))
  rw [card_fin, nsmul_eq_mul] at valuation_monomial_lt_comparison
  push_cast at valuation_monomial_lt_comparison
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.filtration_mass ξ).toReal_nonneg).trans valuation_monomial_lt_comparison) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [alternating_filtration_weight]
  linarith

theorem filtration_level_of_weighted_condition (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, filtration_level_condition (z i) (r * ϑ))
    (hξ : L.weighted_filtration_condition ν ϑ z ξ) : filtration_level_condition ξ (r * ϑ) := by
  obtain ⟨coordinate_values, h', range⟩ := L.exists_integral_derivation_witness hν (show (0 : ℝ) < ϑ from theta_pos_1) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ coordinate_values ≤ 0 := by simpa using hξ.exists_eval_growth_lipschitz h'
  rwa [dist_le_zero.1 this]

theorem sq_le_threshold_add_error (hξ : L.weighted_filtration_condition ν ϑ z ξ) (range : filtration_level_condition ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : Mri_100 L.S, (∀ s, L.eval_bind_1 s Ξ = paired_integral_term hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ exists_large_parameter_threshold hM ν ϑ r z σ + isi_100 ξ ^ 2 - alternating_filtration_weight L ν ϑ r z ξ σ := by
  obtain ⟨H, exi_115, con_105, exists_weighted_homogeneous_monic_relation⟩ := exists_common_number_field L h (scaled_pair_sum ϑ r z σ)
  have ev : ∀ s, L.eval_bind_1 s ((ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) = paired_integral_term hM ν ϑ r z σ s := fun s => by
    rw [L.eval_bind_scalar_action, L.eval_bind_smul, exi_115, pair_sum_translation_formula hM h]
  refine ⟨_, ev, ?_⟩
  have weighted_equivariant_vector : L.filtration_mass H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top con_105
  have h_loc_55 : L.filtration_mass ((ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) = ϑ * L.filtration_mass H := by rw [L.mass_scalar_action, L.filtration_mass_smul]
  have up := hξ.weighted_height_le_finrank_mul (ζ := (ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) (h_loc_55 ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top weighted_equivariant_vector)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (fixed_pair_coefficient_bound_nonneg _) con_105) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (exists_weighted_homogeneous_monic_relation ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : matrix_family_bilinear_form ((ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) ξ = ϑ * matrix_family_bilinear_form ξ H + -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average := by
    rw [Mri_100.pairing_translate_left, bilinear_form_smul_left, matrix_family_pairing_comm]
  simp only [RankPreservingEvaluation.weighted_filtration_value, ev, h_loc_55, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_sq_eq_symm_integral, exists_large_parameter_threshold, ← ev 0, L.integral_test_eval_bind, scaled_pair_sum_coefficient_bound hM h, alternating_filtration_weight]
  linarith

theorem exists_error_with_mean_bound (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ))
    (hξ : L.weighted_filtration_condition ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) ^ 2 ≤ err σ := by
  have range := filtration_level_of_weighted_condition theta_pos_1 hν hπ (fun i => (hz i).2) hξ
  have mab_100 : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) ^ 2 ≤
      exists_large_parameter_threshold hM ν ϑ r z σ + isi_100 ξ ^ 2 - alternating_filtration_weight L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, h_loc_23822⟩ := sq_le_threshold_add_error hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.eval_bind_dist_le s Ξ ξ) 2).trans h_loc_23822
  refine ⟨fun σ => exists_large_parameter_threshold hM ν ϑ r z σ + isi_100 ξ ^ 2 - alternating_filtration_weight L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * reduction_of_canonical_height_hypotheses ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [reduction_of_canonical_height_hypotheses, h] using (sq_nonneg _).trans (mab_100 σ h 0)
    · have := filtration_term_quadratic_bound (ν := ν) (z := z) range σ
      simp only [reduction_of_canonical_height_hypotheses, h, ite_false, term_eq_zero_of_not_injective hM h]
      linarith [sq_nonneg (isi_100 ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, sum_eq_weighted_filtration_value theta_pos_1 hz,
      hξ.filtration_value_eq_square]
    have h₁ := expectation_error_le hM theta_pos_1 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (expected_reduction_le (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [reduction_of_canonical_height_hypotheses, h] using mab_100 σ h s

end Ari_102.PrimeLocalAnalysis.AverageEstimates
