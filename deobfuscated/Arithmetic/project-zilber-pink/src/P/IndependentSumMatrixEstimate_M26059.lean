module
public import P.ArithmeticMeasureData_M68006
public import P.UniformizationOfVectorAction_M20273
public import P.ConjugateActionErrorLeQuarter_M34304
public import P.GaloisReindexScaledWeights_M17786
public import P.GaloisReindexUpdate_M04088
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition.NumberFieldDistribution_2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArithmeticMeasureData

variable {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ} {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind}
  {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : PadicUltrascaleConfiguration K Alg_100 a uniform_polynomial_criterion_bind Λ X x y lo hi pos α₀ lo' hi'} {h_arg_11765 : L ≃ₐ[ℚ] L} (has_normalized_inverse_data : ArithmeticMeasureData I h_arg_11765)

theorem upper_left_square_corner_bounds (v : has_normalized_inverse_data.C) : has_normalized_inverse_data.D.SquareCornerBounds (has_normalized_inverse_data.D.ul v) (has_normalized_inverse_data.exists_real_separating_element v) := by
  obtain ⟨-, -, hXD, -, -, hUy, -, -⟩ := has_normalized_inverse_data.hD
  refine ⟨w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v), ArithmeticIntegration.conjugate_complex_action has_normalized_inverse_data v, ?_,
    NumberFieldDistribution_2.exists_coordinate_extension K I.ok I.eventually_norm_sub_fderiv_le_second_variable has_normalized_inverse_data.hD Λ (has_normalized_inverse_data.D.complex_vector_action v) (ArithmeticIntegration.uniformization_of_vector_action has_normalized_inverse_data v)⟩
  show thi_100 (fun o => w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v) o ≠ w.conjugate_integer_family 1 has_normalized_inverse_data.D.integer_index_set.X o + has_normalized_inverse_data.D.ul v * w.conjugate_integer_family 1 (has_normalized_inverse_data.D.integer_index_set.U (.inr ())) o) ≤ _
  rw [hXD, hUy]
  exact NumberFieldVolume_5.conjugate_action_error_le_quarter has_normalized_inverse_data v

theorem action_quadratic_bound (v : has_normalized_inverse_data.C) : has_normalized_inverse_data.E.SquareCornerBounds (has_normalized_inverse_data.D.ul v) (has_normalized_inverse_data.common_quadratic_bound v) := by
  obtain ⟨-, -, hXE, -, -, h_arg_14828, -, -⟩ := has_normalized_inverse_data.hE
  have hK := GaloisMeasure_4.galois_reindex_scaled_weights K Alg_100 I.ok.2 pos I.indicator_injective_1
  refine ⟨w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v), ArithmeticIntegration.conjugate_complex_action has_normalized_inverse_data v, ?_,
    NumberFieldDistribution_2.exists_coordinate_extension K hK I.eventually_norm_sub_fderiv_le_second_variable has_normalized_inverse_data.hE has_normalized_inverse_data.number_field_identity (has_normalized_inverse_data.D.complex_vector_action v) (ArithmeticIntegration.uniformization_of_vector_action has_normalized_inverse_data v)⟩
  show thi_100 (fun o => w.conjugate_integer_family 1 (has_normalized_inverse_data.D.complex_vector_action v) o ≠ w.conjugate_integer_family 1 has_normalized_inverse_data.E.integer_index_set.X o + has_normalized_inverse_data.D.ul v * w.conjugate_integer_family 1 (has_normalized_inverse_data.E.integer_index_set.U (.inr ())) o) ≤ _
  rw [hXE, h_arg_14828]
  exact NumberFieldVolume_5.conjugate_action_error_le_quarter has_normalized_inverse_data v

theorem normalized_inverse_field_condition : has_normalized_inverse_data.E.residue_measure_condition_at has_normalized_inverse_data.u' := by
  classical
  obtain ⟨hτ, -⟩ := has_normalized_inverse_data.hE
  have hK := GaloisMeasure_4.galois_reindex_scaled_weights K Alg_100 I.ok.2 pos I.indicator_injective_1
  have ha' := GaloisExtensions_2.galois_reindex_update pos I.indicator_injective_1 α₀ x y I.pos_base_eq I.not_mem_range_pos σ (model_weight_family K)
  have ha'' : FlatUltrafilterModel.galois_reindex_weights (Function.update pos α₀ y) σ (model_weight_family K) =
      FlatUltrafilterModel.galois_reindex_weights pos σ (model_weight_family K) ∘ Equiv.swap (x, σ) (y, σ) := by
    convert ha'
  have h := NumberFieldDistribution_2.ultrascale_weight_swap K hK I.eventually_norm_sub_fderiv_le_second_variable has_normalized_inverse_data.hE ha'' has_normalized_inverse_data.field_identity_1
  unfold ResidueMeasureParameters.residue_measure_condition_at
  rw [hτ]
  convert h
  rfl

theorem residue_test_eq_base (v : has_normalized_inverse_data.C) : isi_100 (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element v)) = isi_100 (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) := by
  obtain ⟨g, hx, -⟩ := ArithmeticIntegration.orbit_range_eq_smul has_normalized_inverse_data v
  have h1 : isi_100 (w.map_105 p (g • Λ.field_range_le_of_ratios_generate X)) = isi_100 (g • Λ.field_range_le_of_ratios_generate X) := (MaskedCoefficientBounds.residue_map_preserves_invariants _ _ _).2
  have h2 : isi_100 (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) = isi_100 (Λ.field_range_le_of_ratios_generate X) := (MaskedCoefficientBounds.residue_map_preserves_invariants _ _ _).2
  rw [hx, ArithmeticIntegration.separating_element_range has_normalized_inverse_data, h1, h2, ArithmeticIntegration_2.prime_local_test_smul]

theorem residue_test_eq_base_1 (v : has_normalized_inverse_data.C) : isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound v)) = isi_100 (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) := by
  obtain ⟨g, -, hu⟩ := ArithmeticIntegration.orbit_range_eq_smul has_normalized_inverse_data v
  have h1 : isi_100 (w.map_105 p (g • has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X)) = isi_100 (g • has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X) := (MaskedCoefficientBounds.residue_map_preserves_invariants _ _ _).2
  have h2 : isi_100 (w.map_105 p (has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X)) = isi_100 (has_normalized_inverse_data.number_field_identity.field_range_le_of_ratios_generate X) := (MaskedCoefficientBounds.residue_map_preserves_invariants _ _ _).2
  rw [hu, ArithmeticIntegration.identity_field_range has_normalized_inverse_data, h1, h2, ArithmeticIntegration_2.prime_local_test_smul]

theorem independent_sum_matrix_estimate (v : has_normalized_inverse_data.C) :
    matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element v)) (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound v)) = matrix_family_bilinear_form (w.map_105 p (has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀)) (w.map_105 p (has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀)) := by
  obtain ⟨g, hx, hu⟩ := ArithmeticIntegration.orbit_range_eq_smul has_normalized_inverse_data v
  have hr : ∀ z : w.W.M.F, w.map_105 p (g • z) = g • w.map_105 p z := fun z => MaskedCoefficientBounds.residue_map_permute _ _ g z
  rw [hx, hu, ArithmeticIntegration.separating_element_range has_normalized_inverse_data, ArithmeticIntegration.identity_field_range has_normalized_inverse_data, hr, hr, bilinear_form_smul_invariant_1]

theorem separator_eq_range : has_normalized_inverse_data.exists_real_separating_element has_normalized_inverse_data.D.c₀ = Λ.field_range_le_of_ratios_generate X := by
  exact ArithmeticIntegration.separating_element_range has_normalized_inverse_data

theorem small_range_comp : has_normalized_inverse_data.common_quadratic_bound has_normalized_inverse_data.D.c₀ =
    K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds fun α => I.ok.2 (pos α)) fun α => X (pos α) := by
  rw [ArithmeticIntegration.identity_field_range has_normalized_inverse_data]
  exact has_normalized_inverse_data.exists_ad_nilpotent_eigenvector X (PlaceMeasure_11.uniform_comp_injective Alg_100 pos I.indicator_injective_1 X I.eventually_norm_sub_fderiv_le_second_variable)

theorem small_range_update : has_normalized_inverse_data.u' = K.U.small_range_observable (fun α => Alg_100 (Function.update pos α₀ y α)) (K.small_range_sequence_of_bounds fun α => I.ok.2 _)
    fun α => X (Function.update pos α₀ y α) := by
  exact has_normalized_inverse_data.local_witness_eq X (PlaceMeasure_11.uniform_comp_injective Alg_100 _ (ArithmeticIntegration.injective_update_position I.indicator_injective_1 I.not_mem_range_pos) X I.eventually_norm_sub_fderiv_le_second_variable)

end ArithmeticMeasureData

end com_125.Field.Quantitative_1.subspace_bound_condition
