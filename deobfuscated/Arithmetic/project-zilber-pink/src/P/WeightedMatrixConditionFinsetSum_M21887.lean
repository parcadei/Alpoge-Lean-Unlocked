module
public import P.ArithmeticMeasureData_M68006
public import P.IndependentSumMatrixEstimate_M26059
public import P.ResidueMapValuationMatrix_M34458
public import P.FilteredPairCompatible_M28274
public import P.PreservedUnderNonnegShift_M98724
public import P.ExistsUniformTraceBound_M30734
public import P.AdjointRelationOfTraceSqEq_M88747
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsColumnChoiceForDetProduct_M70893
public import P.EntropyLeOfObservable_M67268
public import P.BoundedParameterSetOfLoc_M68071
public import P.FinitePolynomialSystemEstimate_M25480
public import P.ExistsBoundedIntegralRealization_M33384
public import P.WeightedFiberEstimate_M51880

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.MeasuredNumberField

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_matrix_condition_finset_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} {Ξ h_arg_3910 : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) : Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (prime_power_fiber_scaling_finset_sum s u) := by
  apply Mri_100.compatible_ring_filtrations.weighted_condition_of_is_compl h_loc_23822
  have h₁ := sum_bilinear_form_le Ξ s u
  have h₂ := sum_bilinear_form_le h_arg_3910 s u
  have h₀ : ∑ i ∈ s, (matrix_family_bilinear_form Ξ (u i) + matrix_family_bilinear_form h_arg_3910 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm Ξ, matrix_family_pairing_comm h_arg_3910]; exact Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) Ξ, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) h_arg_3910]
  linarith

theorem bilinear_form_finset_sum {K : Type} [Field K] {W : NormalizedMeasureAction K} {Ξ h_arg_3910 : W.M.F} (h_loc_23822 : Mri_100.compatible_ring_filtrations Ξ h_arg_3910) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition Ξ h_arg_3910 (u i)) :
    matrix_family_bilinear_form Ξ (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form Ξ (u i) := by
  have h₁ := sum_bilinear_form_le Ξ s u
  have h₂ := sum_bilinear_form_le h_arg_3910 s u
  have h₀ : ∑ i ∈ s, (matrix_family_bilinear_form Ξ (u i) + matrix_family_bilinear_form h_arg_3910 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [matrix_family_pairing_comm Ξ, matrix_family_pairing_comm h_arg_3910]; exact Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  have hb : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) Ξ + matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum s u) h_arg_3910 = 0 := Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_23822 (weighted_matrix_condition_finset_sum h_loc_23822 s h)
  rw [matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) Ξ, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum s u) h_arg_3910] at hb
  linarith

theorem coordinate_family_estimate (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {ν : Type} [Fintype ν] [DecidableEq ν] {Alg_100 : ν → ℕ}
    [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ} (Λ : w.Inv_100 sc ν Alg_100 a o)
    {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} (hU : ∀ γ, siegel_uniformization_1 (X γ)) (z : ν) {B : FilteredNilpotentGenerators} (hB : B.Is (X z))
    (hoff : B.filtered_generator_condition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :
    Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) ∧ matrix_family_bilinear_form (B.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) = matrix_family_bilinear_form (B.exi_106 w.W) (Λ.part z (X z)) := by
  classical
  haveI : w.W.IsDense := w.is_dense_of_hypotheses
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top w.W) (B.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds B
  have shear_error_le_max : ∀ γ, Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.part γ (X γ)) ∧
      (γ ≠ z → matrix_family_bilinear_form (B.exi_106 w.W) (Λ.part γ (X γ)) = 0) := by
    intro γ
    by_cases hγ : γ = z
    · subst hγ
      exact ⟨top_matrix_condition w.toMaskedCoefficientBounds B (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB (Λ.fix _ _ (hU _))), fun h => absurd rfl h⟩
    · have hfix : PrimeLocalAnalysis.bou_100 (fun o (γ' : {γ // γ ≠ z}) => X γ'.1 o) (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h ⟨γ, hγ⟩
      have hk := weighted_and_vanishing_of_polar w.toMaskedCoefficientBounds B (Λ.preserved_under_nonneg_shift _ _ (hU _)) (hfix.exists_common_exceptional_integer hoff)
      exact ⟨hk.1, fun _ => hk.2.2⟩
  have hk : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) (Λ.field_range_le_of_ratios_generate X) := weighted_matrix_condition_finset_sum h_loc_8599 _ fun γ _ => (shear_error_le_max γ).1
  refine ⟨hk, ?_⟩
  have hip := bilinear_form_finset_sum (Mri_100.compatible_ring_filtrations.symm h_loc_8599) Finset.univ (u := fun γ => Λ.part γ (X γ))
    fun γ _ => Mri_100.weighted_witt_matrix_condition.symm (shear_error_le_max γ).1
  simp only [FlatUltrafilterModel.Inv_100.field_range_le_of_ratios_generate]
  rw [hip, Finset.sum_eq_single z (fun γ _ hγ => (shear_error_le_max γ).2 hγ) (fun h => absurd (Finset.mem_univ z) h)]

theorem weighted_matrix_condition_residue (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {Γ : Type} {Z : characteristic_locus → Γ} {B : FilteredNilpotentGenerators} (hB : B.Is Z) {y : w.W.M.F}
    (hk : Mri_100.weighted_witt_matrix_condition (B.top w.W) (B.exi_106 w.W) y) :
    Mri_100.weighted_witt_matrix_condition (w.map_105 p (B.top w.W)) (w.map_105 p (B.exi_106 w.W)) (w.map_105 p y) ∧
      matrix_family_bilinear_form (w.map_105 p y) (w.map_105 p (B.exi_106 w.W)) = matrix_family_bilinear_form y (B.exi_106 w.W) := by
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (B.top w.W) (B.exi_106 w.W) := filtered_pair_compatible w.toMaskedCoefficientBounds B
  have htop : witt_lift_matrix_condition w.W Z = B.top w.W := by
    simp only [witt_lift_matrix_condition, FilteredNilpotentGenerators.top]
    rw [show Setoid.ker Z = B.exists_complex_lattice_realization from hB]
  have hpu : satisfies_masked_bounds w.toMaskedCoefficientBounds (B.top w.W) := htop ▸ valuation_condition_of_local_1 (h := w.toMaskedCoefficientBounds) (FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product hB)
  have hr := compatible_pair_smul_generators w.toMaskedCoefficientBounds p B 1
  simp only [one_smul] at hr
  refine ⟨(weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p hpu (filtered_generators_condition B) h_loc_8599 h_loc_8599 hk hr).1, ?_⟩
  exact (weighted_matrix_condition_residue_1 w.toMaskedCoefficientBounds p (filtered_generators_condition B) hpu (Mri_100.compatible_ring_filtrations.symm h_loc_8599) (Mri_100.compatible_ring_filtrations.symm h_loc_8599) (Mri_100.weighted_witt_matrix_condition.symm hk)
    (Mri_100.compatible_ring_filtrations.symm hr)).2.1

theorem filtered_generators_erase {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    {X : ∀ γ, characteristic_locus → Γ γ} (hX : siegel_uniformization_1 (fun o γ => X γ o)) (z : ν) :
    ∃ B : FilteredNilpotentGenerators, B.Is (X z) ∧ B.filtered_generator_condition (fun o (γ : {γ // γ ≠ z}) => X γ.1 o) := by
  have hu : siegel_uniformization_1 (exi_114 (X z) (fun o (γ : {γ // γ ≠ z}) => X γ.1 o)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv hX (Equiv.piSplitAt z Γ)
  obtain ⟨h_le_5781, -, h_mem_2304⟩ := uniform_pair_iff.mp hu
  exact siegel_uniformization_1.periodic_relation_of_coefficients h_le_5781 h_mem_2304

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticMeasureData.MeasuredNumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureData

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem exists_compatible_eighth_power_lifts : ∃ B is_degree_bound ternary_matrix : FilteredNilpotentGenerators, (B.Is fun o => (has_normalized_inverse_data.D.integer_index_set.X o, has_normalized_inverse_data.D.integer_index_set.T₀ o, has_normalized_inverse_data.D.Y o)) ∧ is_degree_bound.Is has_normalized_inverse_data.D.integer_index_set.X ∧
    ternary_matrix.Is has_normalized_inverse_data.D.Y ∧
    -measure_eq_2 ^ (-145 : ℤ) ≤ matrix_family_bilinear_form (w.map_105 p has_normalized_inverse_data.u') (w.map_105 p (is_degree_bound.exi_106 w.W)) ∧
    -(has_normalized_inverse_data.D.measure_normalization_constant + measure_eq_2 ^ (-145 : ℤ)) ≤ matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) (w.map_105 p (ternary_matrix.exi_106 w.W)) ∧
    Mri_100.compatible_ring_filtrations (w.map_105 p (B.top w.W)) (w.map_105 p (B.exi_106 w.W)) ∧
    Mri_100.compatible_ring_filtrations (w.map_105 p (is_degree_bound.top w.W)) (w.map_105 p (is_degree_bound.exi_106 w.W)) ∧
    Mri_100.compatible_ring_filtrations (w.map_105 p (ternary_matrix.top w.W)) (w.map_105 p (ternary_matrix.exi_106 w.W)) ∧
    Mri_100.weighted_witt_matrix_condition (w.map_105 p (ternary_matrix.top w.W)) (w.map_105 p (ternary_matrix.exi_106 w.W)) (w.map_105 p has_normalized_inverse_data.u') ∧
    Mri_100.weighted_witt_matrix_condition (w.map_105 p (is_degree_bound.top w.W)) (w.map_105 p (is_degree_bound.exi_106 w.W)) (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) := by
  classical
  obtain ⟨-, -, hX, hT₀, -, hUy, -, ha⟩ := has_normalized_inverse_data.hD
  have hY : has_normalized_inverse_data.D.Y = X y := hUy
  have hU : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 I.eventually_norm_sub_fderiv_le_second_variable).1
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have adj_101 : (0 : ℝ) ≤ measure_eq_2 := by linarith
  obtain ⟨B, hB⟩ := siegel_uniformization_1.exists_filtered_generators I.eventually_norm_sub_fderiv_le_second_variable
  obtain ⟨is_degree_bound, hBX, h_arg_9179⟩ := MeasuredNumberField.filtered_generators_erase I.eventually_norm_sub_fderiv_le_second_variable x
  obtain ⟨ternary_matrix, scale_eq, h_arg_11255⟩ := MeasuredNumberField.filtered_generators_erase I.eventually_norm_sub_fderiv_le_second_variable y
  have hBt : B.Is fun o => (has_normalized_inverse_data.D.integer_index_set.X o, has_normalized_inverse_data.D.integer_index_set.T₀ o, has_normalized_inverse_data.D.Y o) := by
    rw [hY, hX, hT₀]
    show Setoid.ker _ = B.exists_complex_lattice_realization
    rw [← show Setoid.ker (fun o γ => X γ o) = B.exists_complex_lattice_realization from hB]
    ext o o'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      have h1 : X x o = X x o' := congrArg (fun t => t.1) h
      have h2 : ∀ γ : FiniteSystemHypotheses x y, X γ.1 o = X γ.1 o' := fun γ => congrFun (congrArg (fun t => t.2.1) h) γ
      have h3 : X y o = X y o' := congrArg (fun t => t.2.2) h
      funext γ
      by_cases hγx : γ = x
      · subst hγx; exact h1
      · by_cases h_loc_14829 : γ = y
        · subst h_loc_14829; exact h3
        · exact h2 ⟨γ, hγx, h_loc_14829⟩
    · intro h
      rw [Prod.mk.injEq]
      refine ⟨congrFun h x, ?_⟩
      exact Prod.ext (funext fun γ => congrFun h γ.1) (congrFun h y)
  have hxr : x ∉ Set.range (Function.update pos α₀ y) := by
    rintro ⟨α, hα⟩
    by_cases h : α = α₀
    · subst h; rw [Function.update_self] at hα; exact I.hxy hα.symm
    · rw [Function.update_of_ne h] at hα
      exact h (I.indicator_injective_1 (hα.trans I.pos_base_eq.symm))
  have hu' : has_normalized_inverse_data.u' = has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X := rfl
  obtain ⟨h_arg_9177, h_arg_4478⟩ := MeasuredNumberField.coordinate_family_estimate w has_normalized_inverse_data.field_identity_1 hU x hBX h_arg_9179
  obtain ⟨h_arg_2629, -⟩ := MeasuredNumberField.coordinate_family_estimate w has_normalized_inverse_data.field_identity_1 hU y scale_eq h_arg_11255
  obtain ⟨h_arg_2862, -⟩ := MeasuredNumberField.coordinate_family_estimate w Λ hU x hBX h_arg_9179
  obtain ⟨h_arg_4313, h_arg_14080⟩ := MeasuredNumberField.coordinate_family_estimate w Λ hU y scale_eq h_arg_11255
  have h_loc_12378 := MeasuredNumberField.weighted_matrix_condition_residue w p hBX h_arg_9177
  have h_loc_23989 := MeasuredNumberField.weighted_matrix_condition_residue w p scale_eq h_arg_2629
  have h_loc_12273 := MeasuredNumberField.weighted_matrix_condition_residue w p hBX h_arg_2862
  have h_loc_22258 := MeasuredNumberField.weighted_matrix_condition_residue w p scale_eq h_arg_4313
  have h_loc_8599 : ∀ B' : FilteredNilpotentGenerators, Mri_100.compatible_ring_filtrations (w.map_105 p (B'.top w.W)) (w.map_105 p (B'.exi_106 w.W)) := fun B' => by
    have hr := compatible_pair_smul_generators w.toMaskedCoefficientBounds p B' 1
    simp only [one_smul] at hr
    exact hr
  have h_le_5231 : uniform_polynomial_criterion_bind ≤ measure_eq_2 ^ (-145 : ℤ) := by
    have h1 : (sc.T ^ 5)⁻¹ = measure_eq_2 ^ (-150 : ℤ) := by
      rw [K.T_eq, ← pow_mul, zpow_neg]
      norm_cast
    have h2 : measure_eq_2 ^ (-150 : ℤ) ≤ measure_eq_2 ^ (-145 : ℤ) := zpow_le_zpow_right₀ pol_110 (by norm_num)
    linarith [I.self_le]
  have h_loc_6445 : isi_100 (ternary_matrix.top w.W) ^ 2 ≤ sc.T ^ 2 := by
    have htop : witt_lift_matrix_condition w.W (X y) = ternary_matrix.top w.W := by
      simp only [witt_lift_matrix_condition, FilteredNilpotentGenerators.top]
      rw [show Setoid.ker (X y) = ternary_matrix.exists_complex_lattice_realization from scale_eq]
    rw [← htop, local_value_sq_eq (W := w.W) (hU y).1, (hU y).H]
    have hcard : (Fintype.card (mem_of_coordinate_extension w.D (Alg_100 y)) : ℝ) = (Alg_100 y : ℝ) ^ Fintype.card w.D := by
      simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := I.differential_point.2.2.2
    have h_le_2297 : measure_eq_2 ≤ measure_eq_2 ^ (30 * 2) := le_self_pow₀ pol_110 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith
  have h_loc_22842 : has_normalized_inverse_data.D.measure_normalization_constant = FlatUltrafilterModel.ultrascale_orbit_weight sc a y := by
    simp only [ResidueMeasureParameters.measure_normalization_constant, FlatUltrafilterModel.ultrascale_orbit_weight, ha]
    rfl
  have hx0 : has_normalized_inverse_data.field_identity_1.part x (X x) = 0 := by rw [has_normalized_inverse_data.point_witness_eq x hxr]; rfl
  refine ⟨B, is_degree_bound, ternary_matrix, hBt, hX ▸ hBX, hY ▸ scale_eq, ?_, ?_, h_loc_8599 B, h_loc_8599 is_degree_bound, h_loc_8599 ternary_matrix, ?_, ?_⟩
  · rw [hu', h_loc_12378.2, matrix_family_pairing_comm, h_arg_4478, hx0, bilinear_form_zero_right]
    exact neg_nonpos.2 (zpow_nonneg adj_101 _)
  · rw [has_normalized_inverse_data.separator_eq_range, h_loc_22258.2, matrix_family_pairing_comm, h_arg_14080, matrix_family_pairing_comm, h_loc_22842]
    have := Λ.neg_le y (X y) (hU y) ternary_matrix h_loc_6445
    linarith
  · rw [hu']; exact h_loc_23989.1
  · rw [has_normalized_inverse_data.separator_eq_range]; exact h_loc_12273.1

end ArithmeticMeasureData

end com_125.Field.Quantitative_1.subspace_bound_condition
