module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.FilteredWeightApply_M38689
public import P.ApproximationEqOfCoordinatesEq_M42746
public import P.SixDivScaleLeError_M83804

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem common_modulus_weight_bound (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), Function.Injective (domain_weight_vector 𝓔 N) →
    ∀ valuation_range : ℝ, (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) → Real.log valuation_range ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, valuation_range * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, valuation_range * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
    ∀ J' : ∀ α : NormalizedWeightCoordinates κ m, w.InvariantPairApproximation sc (Q' α.2) (normalized_ball_weight g i₀ kl linear_approximation_filter α),
    ∀ (ξ : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q')) (y : Inv_100 w (EquivariantDomainMap 𝓔 N)) (δ : ℝ), Le (scale_valuation_representation 1) ξ y δ →
    ∀ (X : characteristic_locus → EquivariantDomainMap 𝓔 N) (B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q'), siegel_uniformization_1 X → siegel_uniformization_1 B →
      matrix_family_bilinear_form (ξ.Y B) ((Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100).Y B) - δ * Θ ^ C -
               prime_power_residue_family_condition.neg_mul_error_bound sc 5 * (1 + FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y) ≤
        matrix_family_bilinear_form (y.Y X) ((combine_invariant_families 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100).Y X) := by
  classical
  obtain ⟨C₁, c₁, hBs⟩ := ResidueSetMeasure.common_modulus_finset_estimate hH
  obtain ⟨C₂, c₂, h_loc_14898⟩ := ResidueSetMeasure.common_modulus_residue_estimate hH
  refine ⟨max (max C₁ C₂) 4, max c₁ c₂, ?_⟩
  intro w sc g h_le_4956 ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062 Q _ hQ h_loc_21966 J Q' _ hQ' h_le_7962 h_arg_11284 J'
    ξ y δ h_loc_16413 X B h_loc_20584 h_ne_zero_1238
  have hC₁ : C₁ ≤ max (max C₁ C₂) 4 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 4 := le_trans (le_max_right _ _) (le_max_left _ _)
  have submodule_geometry_eq : 4 ≤ max (max C₁ C₂) 4 := le_max_right _ _
  have h_loc_1614 := hBs _ _ hC₁ (le_max_left c₁ c₂) w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062
    Q' hQ' h_le_7962 J'
  have hMod := h_loc_14898 _ _ hC₂ (le_max_right c₁ c₂) w sc g h_le_4956 ε Θ r κ m N ϖ i₀ kl linear_approximation_filter hS 𝓔 hinj valuation_range h_loc_7091 h_loc_15062
    Q hQ h_loc_21966 J Q' hQ' h_le_7962 J'
  have h_loc_434 := h_le_4956.exists_small_power_specialization.1
  set G' : Inv_100 w (has_bounded_valuation_representation (κ := κ) Q') := Inv_100.wei_100 fun α => (J' α).toEquivariantApproximation.toInv_100 with hG'
  set W' := combine_invariant_families (N := N) 𝓔 fun α => (J' α).toEquivariantApproximation.toInv_100 with hW'
  set W := combine_invariant_families (N := N) 𝓔 fun α => (J α).toEquivariantApproximation.toInv_100 with hW
  obtain ⟨B₀, h_arg_12868, h_le_7499⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (has_bounded_valuation_representation (κ := κ) Q') h_loc_20584.1
  have h_loc_2570 : siegel_uniformization_1 (exi_114 B₀ X) := uniform_pair_iff.2 ⟨h_arg_12868, h_loc_20584, h_le_7499⟩
  set differential_growth_estimate : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q' := fun o => scale_valuation_representation 1 (B₀ o) (X o) with hBt
  have h_loc_1969 : siegel_uniformization_1 (exi_114 differential_growth_estimate X) := by
    let e : has_bounded_valuation_representation (κ := κ) Q' × EquivariantDomainMap 𝓔 N ≃ has_bounded_valuation_representation (κ := κ) Q' × EquivariantDomainMap 𝓔 N :=
      { toFun := fun p => (scale_valuation_representation 1 p.1 p.2, p.2)
        invFun := fun p => (scale_valuation_representation (-1) p.1 p.2, p.2)
        left_inv := fun p => by ext α <;> simp [scale_valuation_representation]
        right_inv := fun p => by ext α <;> simp [scale_valuation_representation] }
    exact siegel_uniformization_1.comp h_loc_2570 (PrimeLocalAnalysis.uniform_fibers_of_equiv e)
  have h_loc_5165 : siegel_uniformization_1 differential_growth_estimate := (uniform_pair_iff.1 h_loc_1969).1
  have h_loc_14550 : Indep differential_growth_estimate X := (uniform_pair_iff.1 h_loc_1969).2.2
  have h_le_743 : dist (ξ.Y B₀ ⊞₂ y.Y X) (ξ.Y differential_growth_estimate ⊞₂ y.Y X) ≤ δ := h_loc_16413.2 B₀ X h_loc_2570
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_le_743
  set F : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B₀ with hF
  have h_le_7456 : dist (G'.Y differential_growth_estimate ⊞₂ F) (W'.Y X ⊞₂ F) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := h_loc_1614 B₀ X h_loc_2570
  have h_loc_25078 : dist (W.Y X) (W'.Y X) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := hMod X h_loc_20584
  have h_loc_20310 : mem_polar_cone_1 F := mem_polar_cone_of_local h_arg_12868.1
  have h_loc_4846 : bou_100 B₀ F := bounded_parameter_set_of_loc h_arg_12868.1
  have h_loc_24600 : mem_polar_cone_1 (ξ.Y B₀) := mem_polar_cone_of_action_eq_zero (A := w.A) (ξ.mean B₀ h_arg_12868)
  have h_loc_8851 : mem_polar_cone_1 (ξ.Y B₀ ⊞₂ F) := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, ξ.mean B₀ h_arg_12868, h_loc_20310.mul_volume_ball_le_lintegral_of_circle_average, add_zero]
  have scaled_corrections_mem_valuation_subring := (polar_cone_of_indep h_le_7499 h_loc_24600 h_loc_20310 h_loc_8851 (ξ.fix B₀ h_arg_12868) h_loc_4846 (y.fix X h_loc_20584) (W'.fix X h_loc_20584)).2.1
  have BinaryPolynomial_1 := (polar_cone_of_indep h_le_7499 h_loc_24600 h_loc_20310 h_loc_8851 (ξ.fix B₀ h_arg_12868) h_loc_4846 (y.fix X h_loc_20584) (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at BinaryPolynomial_1
  have h_loc_232 : mem_polar_cone_1 (ξ.Y differential_growth_estimate) := mem_polar_cone_of_action_eq_zero (A := w.A) (ξ.mean differential_growth_estimate h_loc_5165)
  have h_loc_11085 : mem_polar_cone_1 (G'.Y differential_growth_estimate) := mem_polar_cone_of_action_eq_zero (A := w.A) (G'.mean differential_growth_estimate h_loc_5165)
  have h_loc_118 : mem_polar_cone_1 (ξ.Y differential_growth_estimate ⊞₂ G'.Y differential_growth_estimate) := by
    refine mem_polar_cone_of_action_eq_zero (A := w.A) ?_
    rw [Mri_100.filtration_sum_projection, ξ.mean differential_growth_estimate h_loc_5165, G'.mean differential_growth_estimate h_loc_5165, add_zero]
  have finite_place_chordal_distance_properties := (polar_cone_of_indep h_loc_14550 h_loc_232 h_loc_11085 h_loc_118 (ξ.fix differential_growth_estimate h_loc_5165) (G'.fix differential_growth_estimate h_loc_5165) (y.fix X h_loc_20584)
    (prime_power_residue_family_condition.FiniteMeasureSum_3.bounded_parameter_set_at_zero X)).2.1
  rw [box_zero_eq_top, bilinear_form_zero_right, add_zero] at finite_place_chordal_distance_properties
  set Y := ξ.Y B₀ ⊞₂ y.Y X with hY
  have P1' : matrix_family_bilinear_form Y (W'.Y X ⊞₂ F) = matrix_family_bilinear_form (ξ.Y B₀) F + matrix_family_bilinear_form (y.Y X) (W'.Y X) := by
    rw [binary_sum_comm (W'.Y X) F]
    exact scaled_corrections_mem_valuation_subring
  have ist_101 := pairing_sub_profile_bound Y (G'.Y differential_growth_estimate ⊞₂ F) (W'.Y X ⊞₂ F)
  rw [P1'] at ist_101
  have ite_101 := pairing_box_add_of_opposite Y (G'.Y differential_growth_estimate) F
  have ite_102 := pairing_sub_profile_bound (G'.Y differential_growth_estimate) Y (ξ.Y differential_growth_estimate ⊞₂ y.Y X)
  rw [matrix_family_pairing_comm (G'.Y differential_growth_estimate) Y, matrix_family_pairing_comm (G'.Y differential_growth_estimate) (ξ.Y differential_growth_estimate ⊞₂ y.Y X), finite_place_chordal_distance_properties] at ite_102
  have fou_104 := pairing_sub_profile_bound (y.Y X) (W.Y X) (W'.Y X)
  have hme_109 : matrix_family_bilinear_form (ξ.Y differential_growth_estimate) (G'.Y differential_growth_estimate) = matrix_family_bilinear_form (ξ.Y B) (G'.Y B) := ResidueSetMeasure.bilinear_form_independent_of_sample ξ G' differential_growth_estimate B h_loc_5165 h_ne_zero_1238
  have h_le_2655 : FiniteIndexData.specialized_height_data ξ = isi_100 (ξ.Y B₀) := FiniteIndexData.siegel_value_eq_of_uniformization ξ B₀ h_arg_12868
  have hny : FiniteIndexData.specialized_height_data y = isi_100 (y.Y X) := FiniteIndexData.siegel_value_eq_of_uniformization y X h_loc_20584
  have h_loc_24771 : isi_100 Y ≤ FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y := by
    rw [h_le_2655, hny]
    exact prime_power_residue_family_condition.FiniteMeasureSum_3.uniformization_weighted_bound (ξ.Y B₀) (y.Y X)
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have h_ne_zero_496 : isi_100 (G'.Y differential_growth_estimate) ≤ Θ ^ (max (max C₁ C₂) 4) :=
    (ResidueSetMeasure.approximation_family_estimate h_le_4956.exists_small_power_specialization hS J' differential_growth_estimate h_loc_5165).trans (pow_le_pow_right₀ h_le_5806 submodule_geometry_eq)
  have hs0 : 0 ≤ FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y := by
    rw [h_le_2655, hny]
    exact add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
  have adj_101 : (0 : ℝ) ≤ sc.T := le_trans (by positivity) h_loc_434
  have h_lt_1240 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 4 := Real.rpow_nonneg adj_101 _
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101 _
  have hlo_101 := ResidueSetMeasure.residue_error_four_le_five sc h_loc_434
  have evr_100 : isi_100 Y * dist (G'.Y differential_growth_estimate ⊞₂ F) (W'.Y X ⊞₂ F) ≤ (FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y) * prime_power_residue_family_condition.neg_mul_error_bound sc 4 :=
    mul_le_mul h_loc_24771 h_le_7456 dist_nonneg hs0
  have def_100 : isi_100 (G'.Y differential_growth_estimate) * dist Y (ξ.Y differential_growth_estimate ⊞₂ y.Y X) ≤ Θ ^ (max (max C₁ C₂) 4) * δ :=
    mul_le_mul h_ne_zero_496 h_le_743 dist_nonneg (by positivity)
  have par_102 : isi_100 (y.Y X) * dist (W.Y X) (W'.Y X) ≤ FiniteIndexData.specialized_height_data y * prime_power_residue_family_condition.neg_mul_error_bound sc 4 := by
    rw [hny]
    exact mul_le_mul_of_nonneg_left h_loc_25078 (matrix_norm_nonneg _)
  have auxiliary_height_bound : (FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y) * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 4) ≤ (FiniteIndexData.specialized_height_data ξ + FiniteIndexData.specialized_height_data y) * prime_power_residue_family_condition.neg_mul_error_bound sc 5 :=
    mul_le_mul_of_nonneg_left hlo_101 hs0
  have polynomial_matrix_data_1 : 0 ≤ FiniteIndexData.specialized_height_data y * prime_power_residue_family_condition.neg_mul_error_bound sc 4 := mul_nonneg (by rw [hny]; exact matrix_norm_nonneg _) h_lt_1240
  have ideal_polynomial_data : 0 ≤ FiniteIndexData.specialized_height_data ξ * prime_power_residue_family_condition.neg_mul_error_bound sc 4 := mul_nonneg (by rw [h_le_2655]; exact matrix_norm_nonneg _) h_lt_1240
  have a1 := abs_le.1 ist_101
  have a3 := abs_le.1 ite_102
  have le_one_sub_inv_mul := abs_le.1 fou_104
  rw [← hme_109]
  nlinarith [a1.1, a1.2, a3.1, a3.2, le_one_sub_inv_mul.1, le_one_sub_inv_mul.2]

end ExtendedRiemannHypothesis_1.Filter
