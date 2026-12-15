module

public import P.ReductionOfCanonicalHeightHypotheses_M40256

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.AverageEstimates
open MetricCone Finset

theorem interval_integral_le_lintegral {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞)
    (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) : ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hf)]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono hg ?_)
  exact (lintegral_mono fun t => h t).trans (setLIntegral_le_lintegral _ _)

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)

theorem filtration_action_invariant (s : K) (ξ : Mri_100 L.S) : (L.eval_bind_1 s ξ).mul_volume_ball_le_lintegral_of_circle_average = ξ.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ ξ

theorem exists_common_number_field {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : Mri_100 L.S, (∀ s, L.eval_bind_1 s H = (transcendental_second_coordinate hM hc U).exi_113 (s, 1)) ∧
      L.filtration_mass H ≤ ENNReal.ofReal (transcendental_second_coordinate hM hc U).coefficient_bound_of_algebraic_independence ∧
      ∀ (ξ : Mri_100 L.S) (R : ℝ), 0 ≤ R → filtration_level_condition ξ R → L.filtration_mass ξ ≠ ∞ →
        ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (L.eval_bind_1 (c v) ξ) - (L.filtration_mass ξ).toReal ≤ matrix_family_bilinear_form ξ H := by
  obtain ⟨H, exi_115, con_105, hip⟩ := L.hn (weighted_transform_data_1 c hc U)
  have ev : ∀ s, L.eval_bind_1 s H = (transcendental_second_coordinate hM hc U).exi_113 (s, 1) := fun s => Mri_100.ext (funext (exi_115 s))
  refine ⟨H, ev, con_105, fun ξ R hR hξ fin => ?_⟩
  have modular_coordinate_reindexing : ∀ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) (L.eval_bind_1 (c v) ξ) = -R * val (U v) +
      ∫ a in -R..R, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) := fun v => by
    have hr := (L.filtration_level_eval_bind_iff (c v)).2 hξ
    rw [matrix_family_pairing_comm, Mri_100.pairing_eq_integral_add_boundary hR hr.1 hr.2, Mri_100.residual_total_eq_val]
  have i₁ : ∀ v, IntervalIntegrable (fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)))
      volume (-R) R := fun v => Mri_100.interval_integrable_step_pairing _ _ _ _
  have i₂ : IntervalIntegrable (fun a => ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => i₁ v).congr fun a _ => by simp
  have i₃ := Mri_100.interval_integrable_step_pairing ξ H (-R) R
  have key := interval_integral_le_lintegral (by linarith : -R ≤ R) (g := fun a => L.dg (ξ.step a))
    (f := fun a => ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 (c v) ξ).step a)) (Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) H) (i₂.sub i₃) fin fun a => by
    by_cases hx : L.dg (ξ.step a) = ∞
    · simp [hx]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hip U c (fun _ => rfl) (fun _ => rfl) (ξ.step a) hx
    simp only [Mri_100.bilinear_residual_eq_val_inf, inf_comm] at this ⊢
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub i₂ i₃,
    intervalIntegral.integral_finsetSum fun v _ => i₁ v] at key
  change _ ≤ (L.filtration_mass ξ).toReal at key
  rw [Mri_100.pairing_eq_integral_add_boundary hR hξ.1 hξ.2, ← filtration_action_invariant L 0, ev, action_eq_sum_valuations]
  simp only [modular_coordinate_reindexing, sum_add_distrib, ← mul_sum]
  exact sub_le_iff_le_add'.2 (by linarith [key])

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ}
  {z : ι → M.F} {ξ : Mri_100 L.S}

def alternating_filtration_weight (L : RankPreservingEvaluation M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : Mri_100 L.S)
    (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average + ϑ * (∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (L.eval_bind_1 (ν (σ v)) ξ) - (L.filtration_mass ξ).toReal)

theorem sum_eq_weighted_filtration_value (theta_pos_1 : 0 < ϑ) (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) (ξ : Mri_100 L.S) :
    (𝔼 σ : Fin (2 * r) → ι, alternating_filtration_weight L ν ϑ r z ξ σ) = L.weighted_filtration_value ν ϑ z ξ := by
  have relation_term_weight : ∀ i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ) = -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average +
      ϑ * ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ) := fun i => by
    rw [residual_linear_form_bound theta_pos_1 (hz i), filtration_action_invariant]; rfl
  have node : ∀ v : Fin (2 * r), (𝔼 σ : Fin (2 * r) → ι, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v))
      (L.eval_bind_1 (ν (σ v)) ξ)) = 𝔼 i, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ) :=
    fun v => expect_eval_eq_expect (fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (indexed_filtration_subspace ϑ r (z i) v)) (L.eval_bind_1 (ν i) ξ)) v
  simp only [alternating_filtration_weight, RankPreservingEvaluation.weighted_filtration_value, relation_term_weight, mul_sub, expect_add_distrib, expect_sub_distrib,
    ← mul_expect, Fintype.expect_const, expect_sum_comm, node]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem filtration_term_quadratic_bound (hξ : filtration_level_condition ξ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    alternating_filtration_weight L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : paired_integrals_eq_diagonal (M.Sub Unit) = 1 := hM
  have hn : isi_100 ξ ≤ r * ϑ := height_le_of_filtration L.iterate_growth_le (by positivity) hξ
  have h₁ := (abs_le.1 ((abs_projection_le_of_bounded L.iterate_growth_le ξ).trans hn)).1
  have h₂ : ∑ v, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (scaled_pair_sum ϑ r z σ v)) (L.eval_bind_1 (ν (σ v)) ξ) ≤ 2 * r * (r * ϑ) := by
    refine (Finset.sum_le_sum fun v _ => (le_abs_self _).trans ((abs_bilinear_form_le hm _ _).trans
      ((L.integral_test_eval_bind _ ξ).le.trans hn))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have h₃ := mul_le_mul_of_nonneg_left (by linarith [(L.filtration_mass ξ).toReal_nonneg] :
    _ - (L.filtration_mass ξ).toReal ≤ 2 * r * (r * ϑ)) ϑ.coe_nonneg
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ r * ϑ)
  have h₅ : -(r * ϑ) * ξ.mul_volume_ball_le_lintegral_of_circle_average ≤ ((r : ℝ) * ϑ) ^ 2 := by nlinarith [h₄]
  have h₆ : (ϑ : ℝ) * (2 * r * (r * ϑ)) = 2 * ((r : ℝ) * ϑ) ^ 2 := by ring
  rw [alternating_filtration_weight]
  linarith

theorem filtration_level_of_weighted_condition (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, filtration_level_condition (z i) (r * ϑ)) (hξ : L.weighted_filtration_condition ν ϑ z ξ) : filtration_level_condition ξ (r * ϑ) := by
  have h_loc_5316 : (0 : ℝ) < ϑ := theta_pos_1
  obtain ⟨ζ, hζ, hr⟩ := L.exists_integral_derivation_witness hν h_loc_5316 (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hπ h_loc_5316.le]) z hz
  have := hξ.exists_eval_growth_lipschitz hζ
  simp only [dist_self, expect_const_zero] at this
  rwa [dist_le_zero.1 this]

theorem sq_le_threshold_add_error (hξ : L.weighted_filtration_condition ν ϑ z ξ) (range : filtration_level_condition ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : Mri_100 L.S, (∀ s, L.eval_bind_1 s Ξ = paired_integral_term hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ exists_large_parameter_threshold hM ν ϑ r z σ + isi_100 ξ ^ 2 - alternating_filtration_weight L ν ϑ r z ξ σ := by
  obtain ⟨H, exi_115, con_105, hip⟩ := exists_common_number_field L h (scaled_pair_sum ϑ r z σ)
  have ev : ∀ s, L.eval_bind_1 s ((ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) = paired_integral_term hM ν ϑ r z σ s := fun s => by
    rw [RankPreservingEvaluation.eval_bind_scalar_action, RankPreservingEvaluation.eval_bind_smul, exi_115, pair_sum_translation_formula hM h]
  refine ⟨_, ev, ?_⟩
  have hH : L.filtration_mass H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top con_105
  have A := hξ.weighted_height_le_finrank_mul (ζ := (ϑ • H).represents_ultralimit_scalar_action (-(r * ϑ))) (by
    rw [RankPreservingEvaluation.mass_scalar_action, RankPreservingEvaluation.filtration_mass_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top hH)
  have lift := mul_le_mul_of_nonneg_left (hip ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have deg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (fixed_pair_coefficient_bound_nonneg _) con_105)
    (sq_nonneg (ϑ : ℝ))
  simp only [RankPreservingEvaluation.weighted_filtration_value, ev, RankPreservingEvaluation.mass_scalar_action, RankPreservingEvaluation.filtration_mass_smul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Mri_100.pairing_translate_left, bilinear_form_smul_left] at A
  rw [dist_sq_eq_symm_integral, Mri_100.pairing_translate_left, bilinear_form_smul_left, ← L.integral_test_eval_bind 0, ev, exists_large_parameter_threshold, alternating_filtration_weight,
    scaled_pair_sum_coefficient_bound hM h, matrix_family_pairing_comm H]
  rw [matrix_family_pairing_comm H] at A
  simp only [Function.comp] at lift
  nlinarith

theorem exists_error_with_mean_bound (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ : 2 * r * π ≤ 1)
    (hz : ∀ i, scale_radius_condition (z i) ϑ (r * ϑ)) (hξ : L.weighted_filtration_condition ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (paired_integral_term hM ν ϑ r z σ s) (L.eval_bind_1 s ξ) ^ 2 ≤ err σ := by
  have range := filtration_level_of_weighted_condition theta_pos_1 hν hπ (fun i => (hz i).2) hξ
  refine ⟨fun σ => exists_large_parameter_threshold hM ν ϑ r z σ + isi_100 ξ ^ 2 - alternating_filtration_weight L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * reduction_of_canonical_height_hypotheses ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · obtain ⟨Ξ, -, hd⟩ := sq_le_threshold_add_error hξ range h
      simp only [reduction_of_canonical_height_hypotheses, h, ite_true, mul_zero, add_zero]
      exact (sq_nonneg _).trans hd
    · simp only [reduction_of_canonical_height_hypotheses, h, ite_false, mul_one, term_eq_zero_of_not_injective hM h]
      nlinarith [filtration_term_quadratic_bound (ν := ν) (z := z) range σ, sq_nonneg (isi_100 ξ)]
  · have e := mul_le_mul_of_nonneg_left (expected_reduction_le (r := r) hν)
      (by positivity : (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2)
    simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
      sum_eq_weighted_filtration_value theta_pos_1 hz, hξ.filtration_value_eq_square]
    nlinarith [expectation_error_le hM theta_pos_1 hν hz]
  · obtain ⟨Ξ, exi_115, hd⟩ := sq_le_threshold_add_error hξ range h
    rw [← exi_115 s]
    refine (pow_le_pow_left₀ dist_nonneg (L.eval_bind_dist_le s Ξ ξ) 2).trans (hd.trans_eq ?_)
    simp [reduction_of_canonical_height_hypotheses, h]

end Ari_102.PrimeLocalAnalysis.AverageEstimates
