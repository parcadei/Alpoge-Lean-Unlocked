module
public import P.IndependentSumMatrixEstimate_M26059
public import P.WeightedMatrixConditionFinsetSum_M21887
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

namespace com_125.Field.Quantitative_1.subspace_bound_condition.GlobalMeasure_4.PrimePlaceMeasure_1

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

theorem weight_integral_extend (sc : RationalUltrascale) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (translation_domain_condition : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights pos σ translation_domain_condition) γ = weight_family_integral sc.n (Function.extend pos translation_domain_condition 0 γ) := by
  unfold FlatUltrafilterModel.ultrascale_orbit_weight
  rw [Finset.sum_eq_single σ]
  · simp [FlatUltrafilterModel.galois_reindex_weights]
  · intro τ' _ h
    simp [FlatUltrafilterModel.galois_reindex_weights, h, weight_family_integral]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem injective_update_of_not_mem_range_1 {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem inv_pow_le_scale_zpow {measure_eq_2 T : ℝ} (hT : T = measure_eq_2 ^ 30) (pol_110 : 1 ≤ measure_eq_2) : (T ^ 5)⁻¹ ≤ measure_eq_2 ^ (-145 : ℤ) := by
  have h1 : (T ^ 5)⁻¹ = measure_eq_2 ^ (-150 : ℤ) := by
    rw [hT, ← pow_mul, zpow_neg]
    norm_cast
  rw [h1]
  exact zpow_le_zpow_right₀ pol_110 (by norm_num)

end com_125.Field.Quantitative_1.subspace_bound_condition.GlobalMeasure_4.PrimePlaceMeasure_1

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GlobalMeasure_4

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem PrimePlaceMeasure_1.exists_residue_lift_norm_sq_le (z : ν) (hz : K.RelativeDifferentialPointData (Alg_100 z)) (h_loc_12974 : siegel_uniformization_1 (X z)) {B : FilteredNilpotentGenerators} (hB : B.Is (X z)) :
    witt_lift_matrix_condition (w.A.res p.1.P) (X z) = w.map_105 p (B.top w.W) ∧ isi_100 (B.top w.W) ^ 2 ≤ sc.T ^ 2 := by
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  have htop : witt_lift_matrix_condition w.W (X z) = B.top w.W := by
    simp only [witt_lift_matrix_condition, FilteredNilpotentGenerators.top]
    rw [show Setoid.ker (X z) = B.exists_complex_lattice_realization from hB]
  refine ⟨?_, ?_⟩
  · rw [← htop]
    exact (residue_map_valuation_matrix w.toMaskedCoefficientBounds p (FilteredNilpotentGenerators.Is.exists_column_choice_for_det_product hB)).symm
  · rw [← htop, local_value_sq_eq (W := w.W) h_loc_12974.1, h_loc_12974.H]
    have hcard : (Fintype.card (mem_of_coordinate_extension w.D (Alg_100 z)) : ℝ) = (Alg_100 z : ℝ) ^ Fintype.card w.D := by
      simp [mem_of_coordinate_extension, Fintype.card_fun, ZMod.card]
    rw [hcard, Real.log_pow]
    have hs := hz.2.2.2
    have h_le_2297 : measure_eq_2 ≤ measure_eq_2 ^ (30 * 2) := le_self_pow₀ pol_110 (by norm_num)
    rw [K.T_eq, ← pow_mul]
    linarith

theorem left_measure_le_add_error : matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.integer_index_set.X) ≤ has_normalized_inverse_data.D.measure_constant_1 + measure_eq_2 ^ (-145 : ℤ) := by
  classical
  have hX : has_normalized_inverse_data.D.integer_index_set.X = X x := has_normalized_inverse_data.hD.2.2.1
  have hU : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 I.eventually_norm_sub_fderiv_le_second_variable).1
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  obtain ⟨is_degree_bound, hBX, h_arg_9179⟩ := PrimePlaceMeasure_1.filtered_generators_erase I.eventually_norm_sub_fderiv_le_second_variable x
  obtain ⟨kX, iX⟩ := PrimePlaceMeasure_1.coordinate_family_estimate w Λ hU x hBX h_arg_9179
  have representation_comp_vars := PrimePlaceMeasure_1.weighted_matrix_condition_residue w p hBX kX
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (w.map_105 p (is_degree_bound.top w.W)) (w.map_105 p (is_degree_bound.exi_106 w.W)) := by
    have hr := compatible_pair_smul_generators w.toMaskedCoefficientBounds p is_degree_bound 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_ne_zero_193, h_loc_6445⟩ := PrimePlaceMeasure_1.exists_residue_lift_norm_sq_le (K := K) x I.differential_point_data (hU x) hBX
  have h_loc_17537 : has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.integer_index_set.X = w.map_105 p (is_degree_bound.top w.W) := by
    show witt_lift_matrix_condition (w.A.res p.1.P) has_normalized_inverse_data.D.integer_index_set.X = _
    rw [hX]
    exact h_ne_zero_193
  have hm : has_normalized_inverse_data.D.measure_constant_1 = FlatUltrafilterModel.ultrascale_orbit_weight sc a x := by
    simp only [ResidueMeasureParameters.measure_constant_1]
    exact NumberFieldDistribution_2.weight_integral_none has_normalized_inverse_data.hD
  have h_le_5231 : uniform_polynomial_criterion_bind ≤ measure_eq_2 ^ (-145 : ℤ) := I.self_le.trans (PrimePlaceMeasure_1.inv_pow_le_scale_zpow K.T_eq pol_110)
  have to_homogeneous_elimination_data : matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (is_degree_bound.top w.W)) + matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (is_degree_bound.exi_106 w.W))
      = 0 := Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_8599 representation_comp_vars.1
  have hneg := Λ.neg_le x (X x) (hU x) is_degree_bound h_loc_6445
  have e1 : matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (is_degree_bound.exi_106 w.W)) = matrix_family_bilinear_form (Λ.part x (X x)) (is_degree_bound.exi_106 w.W) := by
    rw [representation_comp_vars.2, matrix_family_pairing_comm, iX, matrix_family_pairing_comm]
  rw [h_loc_17537, has_normalized_inverse_data.separator_eq_range, hm]
  linarith

theorem right_measure_le_add_error : matrix_family_bilinear_form (w.map_105 p has_normalized_inverse_data.u') (has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.Y) ≤ has_normalized_inverse_data.E.measure_constant_1 + measure_eq_2 ^ (-145 : ℤ) := by
  classical
  have hY : has_normalized_inverse_data.D.Y = X y := has_normalized_inverse_data.hD.2.2.2.2.2.1
  have hU : ∀ γ, siegel_uniformization_1 (X γ) := (joint_iff_marginals_and_independence.1 I.eventually_norm_sub_fderiv_le_second_variable).1
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith [K.hundred_le_parameter]
  obtain ⟨ternary_matrix, scale_eq, h_arg_11255⟩ := PrimePlaceMeasure_1.filtered_generators_erase I.eventually_norm_sub_fderiv_le_second_variable y
  obtain ⟨kY, iY⟩ := PrimePlaceMeasure_1.coordinate_family_estimate w has_normalized_inverse_data.field_identity_1 hU y scale_eq h_arg_11255
  have card_root_scale := PrimePlaceMeasure_1.weighted_matrix_condition_residue w p scale_eq kY
  have h_loc_8599 : Mri_100.compatible_ring_filtrations (w.map_105 p (ternary_matrix.top w.W)) (w.map_105 p (ternary_matrix.exi_106 w.W)) := by
    have hr := compatible_pair_smul_generators w.toMaskedCoefficientBounds p ternary_matrix 1
    simp only [one_smul] at hr
    exact hr
  obtain ⟨h_ne_zero_193, h_loc_6445⟩ := PrimePlaceMeasure_1.exists_residue_lift_norm_sq_le (K := K) y I.differential_point (hU y) scale_eq
  have h_loc_17537 : has_normalized_inverse_data.D.ControlledFiberMap has_normalized_inverse_data.D.Y = w.map_105 p (ternary_matrix.top w.W) := by
    show witt_lift_matrix_condition (w.A.res p.1.P) has_normalized_inverse_data.D.Y = _
    rw [hY]
    exact h_ne_zero_193
  have hinj := PrimePlaceMeasure_1.injective_update_of_not_mem_range_1 I.indicator_injective_1 α₀ I.not_mem_range_pos
  have ring_hom_ext_of_surjective_mod := hinj.extend_apply (model_weight_family K) 0 α₀
  rw [Function.update_self] at ring_hom_ext_of_surjective_mod
  have h_loc_12911 : FlatUltrafilterModel.ultrascale_orbit_weight sc (FlatUltrafilterModel.galois_reindex_weights (Function.update pos α₀ y) σ (model_weight_family K)) y =
      weight_family_integral sc.n (model_weight_family K α₀) := by
    rw [PrimePlaceMeasure_1.weight_integral_extend, ring_hom_ext_of_surjective_mod]
  have hE : has_normalized_inverse_data.E.measure_constant_1 = weight_family_integral sc.n (model_weight_family K α₀) := by
    simp only [ResidueMeasureParameters.measure_constant_1]
    rw [NumberFieldDistribution_2.weight_integral_none has_normalized_inverse_data.hE, PrimePlaceMeasure_1.weight_integral_extend, ← I.pos_base_eq, I.indicator_injective_1.extend_apply]
  have h_loc_13249 : (sc.T ^ 5)⁻¹ ≤ measure_eq_2 ^ (-145 : ℤ) := PrimePlaceMeasure_1.inv_pow_le_scale_zpow K.T_eq pol_110
  have hu' : has_normalized_inverse_data.u' = has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X := rfl
  have to_homogeneous_elimination_data : matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X)) (w.map_105 p (ternary_matrix.top w.W)) +
      matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X)) (w.map_105 p (ternary_matrix.exi_106 w.W)) = 0 := Mri_100.compatible_ring_filtrations.exists_bounded_integral_realization h_loc_8599 card_root_scale.1
  have hneg := has_normalized_inverse_data.field_identity_1.neg_le y (X y) (hU y) ternary_matrix h_loc_6445
  rw [h_loc_12911] at hneg
  have e1 : matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.field_identity_1.field_range_le_of_ratios_generate X)) (w.map_105 p (ternary_matrix.exi_106 w.W)) = matrix_family_bilinear_form (has_normalized_inverse_data.field_identity_1.part y (X y)) (ternary_matrix.exi_106 w.W) := by
    rw [card_root_scale.2, matrix_family_pairing_comm, iY, matrix_family_pairing_comm]
  rw [h_loc_17537, hu', hE]
  linarith

end GlobalMeasure_4

end com_125.Field.Quantitative_1.subspace_bound_condition
