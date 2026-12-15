module
public import P.BoundedAnalyticChartOfPrime_M69918
public import P.GaloisProfileBaseChangeBound_M98304
public import P.PairStepOfLoc_M33217
public import P.LocalExponentSumSubCorrection_M52190
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.FiniteEntropy_1

theorem RationalBoxApproximation.rational_box_approximation_congr_1 {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : RationalBoxApproximation w sc h η P q D R o ε) :
    ∃ s' : RationalBoxApproximation w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      prime_power_residue_family_condition.siegel_scale_bounds sc p s.y lo U δ → prime_power_residue_family_condition.siegel_scale_bounds sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem finite_family_of_galois_bounds (hH : com_125.galois_field_measure_condition) (hL : galois_measure_property hH) : local_test_condition := by
  obtain ⟨extension_set_of_finset, h_loc_12512⟩ := exists_uniform_window_exponent hH hL
  obtain ⟨nat_matrix_to_real, h_loc_13832⟩ := exists_ultrafilter_window_constant
  obtain ⟨cS, hSc⟩ := exists_uniform_ultrafilter_bound
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := finite_family_scale_estimate_3 extension_set_of_finset nat_matrix_to_real cS (max c₁ (4 * extension_set_of_finset + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm h_mem_156 hf hee he0 hG weight_difference_bound h_loc_441 h_loc_1208 hρ h_loc_1940 hE hε
    h_le_1001 ho hq bounded_integral_weighted_coeff hlo h_loc_1238 hU hδ double_le_scaled_pow h_ne_zero_1266 h_loc_6987 hsup h_loc_14483 hM S
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le h_le_5806 (le_max_left _ _)).trans hG
  have h_le_482 : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_le_5806 (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * extension_set_of_finset + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le h_le_5806 (neg_le_neg (le_max_left _ _))
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_loc_14483.exists_small_power_specialization.1
  have log_height_linear_family : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans h_loc_14483.cubic_splitting_bound
  have first_period_eq : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have h_loc_11128 : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (indexed_exponent 0 e : Λ × Fin (0 + 1) → ℕ) = indexed_exponent 0 e' := funext fun α => by simp only [indexed_exponent, h_loc_11128 α]
    obtain ⟨scalar_tower_submodule_bound, h_arg_13350⟩ := RationalBoxApproximation.rational_box_approximation_congr_1 hq' S
    have hD : weighted_count_estimate h η 0 f e E ≤ weighted_count_estimate h η 0 f e' (E + 1 / Θ) := by
      unfold weighted_count_estimate
      simp only [h_loc_11128]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨differential_mem_sup, hy2⟩ := RationalBoxApproximation.mono (D' := weighted_count_estimate h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ h_le_5806 (by norm_num))) first_period_eq) (by have := inv_nonneg.mpr adj_101.le; linarith)
      h_le_482 scalar_tower_submodule_bound
    refine ⟨differential_mem_sup, fun h_loc_18341 => ?_⟩
    rw [hy2]
    refine residue_condition_mono (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (h_arg_13350 _ _ _ _ h_loc_18341)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have h_le_6843 : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg h_le_3767.le _)
  have hyp : UltrascaleSizeConditions c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, h_mem_156, hf, hee, he0, hG', weight_difference_bound, h_loc_441, h_loc_1208, hρ, h_loc_1940, hE, h_le_6843, h_le_1001, ho, hq, bounded_integral_weighted_coeff, hlo, h_loc_1238, hU, hδ,
      double_le_scaled_pow, h_ne_zero_1266, h_loc_6987, hsup, h_loc_14483, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, h_loc_3728, hV, hF, hsum⟩ := exists_list_of_bounded_steps (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => weight_difference_bound s hs)
  have h_le_7615 : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_le_7615 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp h_loc_3728 hsum'
  have h_mem_2460 := h_loc_12512 N.fourth_power_scale_bounds
  have h_loc_1327 := h_loc_13832 (h_arg_12489 := o + sc.T⁻¹ / 4) N.finite_scale_data
  obtain ⟨hK1, hK2, h_loc_1336, polynomial_extension, h_loc_11136, h_le_2566, h_le_6078, h_le_6747, h_loc_24889, h_arg_11863, h_arg_5736, h_arg_10090⟩ := N.frame_value_nonneg
  have h_loc_448 : scale_root_certificates_2 (1 : ℝ≥0) (indexed_root_certificate m f) = indexed_root_certificate m f := by
    funext α j k; simp [scale_root_certificates_2]
  obtain ⟨h_arg_4724, h_loc_1219⟩ := RationalBoxApproximation.exists_box_approximation_of_eq h_loc_448.symm S
  obtain ⟨smooth_coefficient_estimate, hy0⟩ := RationalBoxApproximation.mono (D' := weighted_count_estimate h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) h_arg_4724
  have h_mem_1279 : ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * (((L.foldl compare_local_sections e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), multiplicity_weight η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, h_le_7615 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have h_loc_2028 : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl compare_local_sections e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, h_le_7615 α hα]
    exact N.log_terms_le_fractional_powers α hα
  obtain ⟨scalar_tower_submodule_bound, h_arg_13350⟩ := log_family_bound_of_comparison h_mem_2460 h_loc_1327 N.height_nonneg_of_separation N.inv_sq_pos N.hG N.aeval_sum_eq_zero_iff_coeff h_loc_3728 hV h_loc_2028
    (A := 1) (by rw [NNReal.coe_one]; exact N.eventual_branched_fiber_bound) le_rfl N.degree_nonneg_of_rank_zero (by rw [h_mem_1279]; exact N.log_exponent_correction)
    N.weighted_error_bound h_le_1001 N.sum_error_le (le_max_right _ _) N.weighted_error_bound_1 hK1 hK2 h_loc_11136 h_le_2566 h_le_6078 h_le_6747 h_loc_1336 polynomial_extension le_rfl N.log_scale_estimate_1
    h_loc_24889 h_arg_11863 h_arg_5736 h_arg_10090 smooth_coefficient_estimate
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * measure_threshold_1 Θ := ⟨_, rfl⟩
  have h_le_3989 : (A : ℝ) = 1 - 2 * L.sum * (measure_threshold_1 Θ : ℝ) := by rw [hA]; exact_mod_cast N.coe_one_sub_eq
  have h_ne_zero_861 : 0 < (A : ℝ) := by rw [h_le_3989]; linarith [N.eventual_branched_fiber_bound]
  have h_ne_zero_421 : A ≠ 0 := by intro h0; rw [h0] at h_ne_zero_861; simp at h_ne_zero_861
  set κ : ℝ≥0 := A⁻¹ with hκ
  have h_loc_3953 : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ h_ne_zero_421
  have h_mem_884 : (κ : ℝ) * (1 - 2 * L.sum * measure_threshold_1 Θ) = 1 := by rw [← h_le_3989]; exact_mod_cast h_loc_3953
  obtain ⟨h_loc_18710, -, h_arg_7716, specialize_bivariate_coeffs_2, definable_relation_of_terms, definable_of_prime_presentations, h_loc_5816, fU, h_arg_6730⟩ := N.of_normalized_weight κ h_mem_884
  have h_loc_11017 : scale_root_certificates_2 κ (scale_root_certificates_2 (1 - 2 * (L.sum : ℝ≥0) * measure_threshold_1 Θ) (indexed_root_certificate m f)) = indexed_root_certificate m f := by
    funext α j k; simp only [scale_root_certificates_2]; rw [← mul_assoc, ← hA, h_loc_3953, one_mul]
  have tangent_size_one_of_height_axioms : ∀ α : Λ × Fin (m + 1), indexed_exponent m (L.foldl compare_local_sections e) α = indexed_exponent m e' α := by
    intro α; simp only [indexed_exponent, hF]; rw [h_le_7615 α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have h_loc_3603 : ∀ α : Λ × Fin (m + 1), Real.log (indexed_exponent m (L.foldl compare_local_sections e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [tangent_size_one_of_height_axioms]; simp [indexed_exponent]
  have h_loc_17468 : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * measure_threshold_1 Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.eventual_branched_fiber_bound]) κ.coe_nonneg
    linarith
  have h_loc_9809 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_le_4474 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have h_loc_24669 : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← h_le_4474] at h_loc_24669
      exact h_loc_24669.trans (Real.rpow_le_rpow (by positivity) h_loc_14483.exists_small_power_specialization.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨differential_mem_sup, -, h_arg_1628⟩ := hSc (k₀ := 0) (k₁ := integer_scale η) (lo := lo)
    (U := U - (L.sum * (Real.log (bounded_analytic_chart_of_prime extension_set_of_finset Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (hle_112 := (sc.T ^ 2)⁻¹) κ
    h_loc_14483.exists_small_power_specialization h_arg_7716 (finite_ball_condition.mono (by linarith) hsup) N.scaled_affine_relations
    (fun α => by rw [h_loc_3603]; exact N.le_log_pow_two _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [h_loc_3603]; exact N.integral_matrix_cast_eq _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.fourth_power_scale_bounds.one_le_z N.fourth_power_scale_bounds.valuation_bound_of_transcendental_ratio N.fourth_power_scale_bounds.rat (N.weighted_error_bound.trans N.fourth_power_scale_bounds.le_half_scale) N.fourth_power_scale_bounds.card_mul_le_scale_1
    (by simpa only [h_mem_1279] using N.measure_estimate_of_compatibility) (fun α => by rw [h_loc_3603]; exact N.exponents _ (Nat.lt_succ_iff.mp α.2.isLt)) N.log_margin_le_1 h_loc_6987
    (by linarith [hyp.root_submonoid_le]) (fun α => by rw [h_loc_11017]; exact N.affine_relations_1 α) h_loc_18710 h_loc_9809 Fintype.card_pos scalar_tower_submodule_bound
  obtain ⟨three_term_support, h_loc_18248⟩ := RationalBoxApproximation.exists_box_approximation_of_eq h_loc_11017 differential_mem_sup
  obtain ⟨h_arg_13770, h_arg_227⟩ := RationalBoxApproximation.rational_box_approximation_congr_1 (q' := indexed_exponent m e') (funext tangent_size_one_of_height_axioms) three_term_support
  obtain ⟨h_arg_1906, h_loc_5651⟩ := RationalBoxApproximation.mono (D' := weighted_count_estimate h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [h_mem_1279] using specialize_bivariate_coeffs_2) definable_relation_of_terms definable_of_prime_presentations (h_loc_5816.trans hc₁) h_arg_13770
  refine ⟨h_arg_1906, fun h_loc_18341 => ?_⟩
  have h0 : prime_power_residue_family_condition.siegel_scale_bounds sc (root_window_weight h η (scale_root_certificates_2 1 (indexed_root_certificate m f))) smooth_coefficient_estimate.y lo U δ := by
    rw [hy0, h_loc_1219, h_loc_448]; exact h_loc_18341
  have h1 := h_arg_13350 δ h0
  have h2 := h_arg_1628 _ h1
  rw [← h_loc_18248, h_loc_11017] at h2
  have h4 := h_arg_227 _ _ _ _ h2
  rw [← h_loc_5651] at h4
  exact residue_condition_mono fU (h_arg_6730 δ hδ) h4

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1
