module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.Core_M99929
public import P.NumField_Measure_M01237
public import P.ResidueFrobeniusPowSmul_M13864
public import P.NondivisibilityIndexBound_M49432
public import P.PolynomialListPairBound_M86260
public import P.GaloisFieldMeasureCondition_M09036
public import P.WeightedMatrixConditionResidue_M40657
public import P.BilinearFormLowerBound_M42036
public import P.WeightBoundOfPointwiseLe_M11702
public import P.ZeroBoundedAndMemPolar_M79256
public import P.PreservedUnderNonnegShift_M98724

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FiniteAggregation

theorem pairing_finset_sum_character (E : BlowupSequenceOpenCover L) {n n' : E.w.W.M.F} (h : Mri_100.compatible_ring_filtrations n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, Mri_100.weighted_witt_matrix_condition n n' (u i)) :
    Mri_100.weighted_witt_matrix_condition n n' (prime_power_fiber_scaling_finset_sum s u) ∧ matrix_family_bilinear_form n (prime_power_fiber_scaling_finset_sum s u) = ∑ i ∈ s, matrix_family_bilinear_form n (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, Mri_100.weighted_witt_matrix_condition n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.weighted_condition_const 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.weighted_matrix_condition_add_2 ha hk, by rw [h.pairing_add_of_complementary ha hk, hip]⟩

theorem coordinate_error_le_galois_weight (k : ℕ) (E : BlowupSequenceOpenCover L) (hE : E.AffineRelationSystem (k + 8)) {m q : ℕ} [NeZero q] {a : galois_weight_type L}
    (ha : E.EncodingSizeBounds m a q) {X : characteristic_locus → mem_of_coordinate_extension E.w.D q} (hX : siegel_uniformization_1 X) :
    matrix_family_bilinear_form (E.ℛ.pow_100 a q X) (witt_lift_matrix_condition E.w.W X) ≤ galois_weight_bound_2 m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hT : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨ha.1, ha.2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha.2.2.2.1⟩
  have h1 := ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.power_basis_pairing_error E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have h_le_1198 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.log_terms_le_fractional_powers.1.1.1
  have he0 := E.sc.ramification_index_pos
  have h3 : E.sc.e * E.sc.T ^ E.nat_matrix_to_real ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.nat_matrix_to_real := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem exists_extension_witness (E : BlowupSequenceOpenCover L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z)) (blo_104 : E.coordinate_extension_condition X) (x : ι) :
    ∃ n : E.w.W.M.F, Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W (X x)) ∧ Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds n ∧
      Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition E.w.W (X x)) n ∧ ∀ a : ι → galois_weight_type L, (∀ z, E.EncodingSizeBounds m (a z) (q z)) →
        Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X x)) n (E.residue_family_element a q X) ∧
        matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W (X x)) (E.residue_family_element a q X) = matrix_family_bilinear_form (witt_lift_matrix_condition E.w.W (X x)) (E.ℛ.pow_100 (a x) (q x) (X x)) := by
  set Z' : characteristic_locus → ∀ z : {z // z ≠ x}, mem_of_coordinate_extension E.w.D (q z) := fun o z => X z o with hZ'
  have hP : siegel_uniformization_1 (exi_114 (X x) Z') :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv blo_104 (Equiv.piSplitAt x (fun z => mem_of_coordinate_extension E.w.D (q z)))
  have h_loc_15161 : ∀ z, siegel_uniformization_1 (X z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 blo_104).1 z
  have h_loc_20694 : Loc (X x) := (h_loc_15161 x).1
  have hF : Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W (X x)) := Quantitative_1.valuation_condition_of_local_1 h_loc_20694
  obtain ⟨n, hn, ho, h_loc_312, h_loc_6529⟩ := ExtendedRiemannHypothesis_1.EquivariantResidueModel.fraction_ring_product_criterion (h := E.w.toMaskedCoefficientBounds) hP (1 : ℝ≥0)
  simp only [one_smul] at ho h_loc_312 h_loc_6529
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep (X x) Z' := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, (ha z).2.2.2.1⟩
  have hfix : ∀ z, bou_100 (X z) (E.ℛ.pow_100 (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (h_loc_15161 z)
  have hN : ∀ z, mem_polar_cone_1 (E.ℛ.pow_100 (a z) (q z) (X z)) := fun z =>
    E.ℛ.preserved_under_nonneg_shift (X z) (hT z) (ha z).2.2.2.2 (h_loc_15161 z)
  have h_loc_10708 : ∀ z (hz : z ≠ x), bou_100 Z' (E.ℛ.pow_100 (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X x)) n (E.ℛ.pow_100 (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact h_loc_312 _ (hfix z)
    · exact h_loc_6529 _ (hN z) (h_loc_10708 z hz)
  have height_bound_scaled_monomial := pairing_finset_sum_character E ho Finset.univ (fun z => E.ℛ.pow_100 (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨height_bound_scaled_monomial.1, ?_⟩
  rw [show E.residue_family_element a q X = prime_power_fiber_scaling_finset_sum Finset.univ (fun z => E.ℛ.pow_100 (a z) (q z) (X z)) from rfl, height_bound_scaled_monomial.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := com_125.Field.Quantitative_1.NumberFieldMeasure_1.independent_polar_cone_estimate E.w.toMaskedCoefficientBounds h_loc_10636 (a := witt_lift_matrix_condition E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.pow_100 (a z) (q z) (X z)) ⟨bounded_parameter_set_of_loc h_loc_20694, hF.preserved_under_nonneg_shift⟩
      (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds (X x)) (com_125.Field.Quantitative_1.NumberFieldMeasure_1.zero_bounded_and_mem_polar E.w.toMaskedCoefficientBounds Z')
      ⟨h_loc_10708 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end FiniteAggregation

open Classical in
theorem exists_polynomial_list_estimate (hH : Quantitative_1.galois_field_measure_condition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, characteristic_locus → mem_of_coordinate_extension E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.filtered_submodule_condition m r₁ F → E.filtered_submodule_condition m r₂ F' → E.compatible_polynomial_bounds (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.RelativeDifferentialPointData m (r₁ + r₂) Q →
      E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.RelativeDifferentialPointData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, SmallRangeSequence E.w E.sc m (q z)) → E.coordinate_extension_condition X → j₁ < E.preserves_product_and_polynomial → j₂ < E.preserves_product_and_polynomial →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ measure_element log_growth_bound_1 : E.w.W.M.F,
      Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W (X x)) ∧ Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds measure_element ∧
      Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds (witt_lift_matrix_condition E.w.W (X y)) ∧ Quantitative_1.satisfies_masked_bounds E.w.toMaskedCoefficientBounds log_growth_bound_1 ∧
      Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition E.w.W (X x)) measure_element ∧ Mri_100.compatible_ring_filtrations (witt_lift_matrix_condition E.w.W (X y)) log_growth_bound_1 ∧
      Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X x)) measure_element (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X) ∧ Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X x)) measure_element (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X) ∧
      Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X y)) log_growth_bound_1 (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X) ∧ Mri_100.weighted_witt_matrix_condition (witt_lift_matrix_condition E.w.W (X y)) log_growth_bound_1 (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X) ∧
      matrix_family_bilinear_form (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X) (witt_lift_matrix_condition E.w.W (X x)) ≤ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      matrix_family_bilinear_form (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X) (witt_lift_matrix_condition E.w.W (X y)) ≤ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F i)) + (E.Z ^ k)⁻¹ ∧
      matrix_family_bilinear_form (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X) (witt_lift_matrix_condition E.w.W (X x)) ≤ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' j)) + (E.Z ^ k)⁻¹ ∧
      matrix_family_bilinear_form (E.residue_family_element (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y) q X) (witt_lift_matrix_condition E.w.W (X y)) ≤ galois_weight_bound_2 m (E.exists_multiple_of_eigenvalue_mem (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 h_loc_17113 hmn _hr hF hF' h_arg_14048 hxy htx h_loc_18247 hle h_arg_6420
    h_arg_10407 h_arg_14508 h_arg_2558 h_arg_9667 h_arg_10191 h_loc_5708 blo_104 h_arg_9579 h_arg_13102 h_arg_10930 h_arg_1088 h_arg_14300
  have h_le_8531 : ∀ z, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => hF.2.2 _ (hle z).1 τ j), h_loc_5708 z⟩
  have h_loc_14015 : ∀ z, E.EncodingSizeBounds m (transform_galois_weights (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.EncodingSizeBounds m (E.exists_multiple_of_eigenvalue_mem (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, h_loc_17113, NumberFieldMeasure_10.weight_bound_of_pointwise_le E (fun τ j => hF'.2.2 _ (hle w).2 τ j), h_loc_5708 z⟩
    unfold transform_galois_weights
    split_ifs <;> exact hG _
  have h_loc_20584 : ∀ z, siegel_uniformization_1 (X z) := fun z => ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := X)).1 blo_104).1 z
  obtain ⟨measure_element, hpX, h_le_6745, h_loc_9544, hX⟩ := FiniteAggregation.exists_extension_witness E m q X blo_104 x
  obtain ⟨log_growth_bound_1, measure_bound_1, h_loc_24771, h_loc_23669, hY⟩ := FiniteAggregation.exists_extension_witness E m q X blo_104 y
  obtain ⟨h_arg_5113, h_arg_7507⟩ := hX _ h_le_8531
  obtain ⟨h_arg_413, h_arg_1897⟩ := hX _ h_loc_14015
  obtain ⟨h_arg_2856, h_arg_3658⟩ := hY _ h_le_8531
  obtain ⟨h_arg_11061, h_arg_9930⟩ := hY _ h_loc_14015
  refine ⟨measure_element, log_growth_bound_1, hpX, h_le_6745, measure_bound_1, h_loc_24771, h_loc_9544, h_loc_23669, h_arg_5113, h_arg_413, h_arg_2856, h_arg_11061, ?_, ?_, ?_, ?_⟩
  · rw [MetricCone.matrix_family_pairing_comm, h_arg_7507, MetricCone.matrix_family_pairing_comm]
    have := FiniteAggregation.coordinate_error_le_galois_weight k E hE (h_le_8531 x) (h_loc_20584 x)
    simpa [htx] using this
  · rw [MetricCone.matrix_family_pairing_comm, h_arg_3658, MetricCone.matrix_family_pairing_comm]
    have := FiniteAggregation.coordinate_error_le_galois_weight k E hE (h_le_8531 y) (h_loc_20584 y)
    simpa [h_loc_18247] using this
  · rw [MetricCone.matrix_family_pairing_comm, h_arg_1897, MetricCone.matrix_family_pairing_comm]
    have := FiniteAggregation.coordinate_error_le_galois_weight k E hE (h_loc_14015 x) (h_loc_20584 x)
    simpa [transform_galois_weights, h_loc_18247] using this
  · rw [MetricCone.matrix_family_pairing_comm, h_arg_9930, MetricCone.matrix_family_pairing_comm]
    have := FiniteAggregation.coordinate_error_le_galois_weight k E hE (h_loc_14015 y) (h_loc_20584 y)
    simpa [transform_galois_weights, Ne.symm hxy, htx] using this

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.IdealMeasure_1

end
