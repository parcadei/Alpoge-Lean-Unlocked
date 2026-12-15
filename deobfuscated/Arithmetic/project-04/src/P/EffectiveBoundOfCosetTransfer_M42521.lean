import P.FieldCompatibilityCondition_M34928
import P.EffectiveFaltingsCosetBoundHolds_M40077
import P.EffectiveBoundConditionHolds_M32890

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
open w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.VojtaEffective_1

private theorem effective_bound_of_coset_transfer : coset_growth_of_stable_lifts :=
  field_extension_of_polynomial_identities FieldExtensionData.finite_type_field_condition FieldExtensionData.valuation_compatibility_holds_1 FieldExtensionData.integral_extension_principle
    (FieldExtensionData.absolute_value_valuation_condition_holds_2 prime_field_extension_criterion) FieldExtensionData.linear_matrix_property ParametricPolynomialPresentation.matrix_field_condition_holds
    ParametricPolynomialPresentation.intermediate_field_polynomial_condition_holds_10 ParametricPolynomialPresentation.multivariate_polynomial_comparison_1 ParametricPolynomialPresentation.finite_ring_condition_holds
    has_negligible_height.number_field_absolute_value_condition_holds_5 effective_faltings_coset_bound_holds effective_coset_transfer_holds Field.independent_specialization_holds Field.absolute_height_condition_holds_3
    Field.absolute_value_lift_2 Field.absolute_value_reduction_1 Field.bounded_polynomial_representation Field.lift_radial_finite_bound
    Field.lifted_place_bound_holds Field.archimedean_bound_holds Field.lifted_absolute_estimate Field.absolute_height_condition_holds_2
    Field.transfer_local_bound Field.absolute_value_field_property Field.compare_integral_absolute_values Field.lifted_local_condition_holds
    Field.absolute_value_bound_holds_1 Field.uniform_point_condition_of_lift Field.intermediate_field_condition_of_lift_1

private theorem effective_faltings_cosets : effective_faltings_coset_bound_transfer :=
  polynomial_relation_condition_1.effective_faltings_cosets_of_bounds polynomial_presentation_property polynomial_relation_condition_1.generator_index polynomial_relation_condition_1.effective_coset_bound_of_vojta_and_iterate

private theorem of_coset_bound_and_transfer : uniform_faltings_coset_bound :=
  bounded_representation_of_field_transfer FieldExtensionData.finite_type_field_condition FieldExtensionData.integral_extension_principle has_negligible_height.height_approximation_condition_holds ValuationIntegralityCriterion.number_field_polynomial_condition_holds_11
    AffineRatioCover.arithmetic_degree_estimate_1 AffineRatioCover.projective_height_formula_and_nonneg effective_faltings_coset_bound_holds effective_coset_transfer_holds Field.bounded_polynomial_representation
    Field.lift_radial_finite_bound GeometricAuxiliaryHypotheses.diagonal_growth_estimate GeometricAuxiliaryHypotheses.polynomial_height_condition_of_coset_bounds GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift_2
    GeometricAuxiliaryHypotheses.number_field_polynomial_condition_holds_1 GeometricAuxiliaryHypotheses.arithmetic_polynomial_bound_holds_6 GeometricAuxiliaryHypotheses.polynomial_coefficient_condition_holds_3 GeometricAuxiliaryHypotheses.arithmetic_polynomial_condition_holds_11 GeometricAuxiliaryHypotheses.exponent_growth_of_polynomial_lift_1
    GeometricAuxiliaryHypotheses.arithmetic_polynomial_hypothesis_holds_2 GeometricAuxiliaryHypotheses.number_field_polynomial_condition_of_lift GeometricAuxiliaryHypotheses.polynomial_integrality_of_lift_and_bound GeometricAuxiliaryHypotheses.lift_absolute_value_bounds_holds
    GeometricAuxiliaryHypotheses.radial_polynomial_lifting GeometricAuxiliaryHypotheses.polynomial_specialization_of_lift GeometricAuxiliaryHypotheses.equivariant_estimate_lift GeometricAuxiliaryHypotheses.polynomial_arithmetic_condition_holds

theorem field_extension_principle_holds : coset_sequence_bound := by
  intro G h₀ hc G' hG'
  have up : ∀ i j, theta_locus_at i G (jump_1^[i + j] G) := (polynomial_presentation_property _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, Num_100 (jump_1^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (polynomial_presentation_property _ ih).2.2.1
  have mid : ∀ i j, theta_locus_at j (jump_1^[i] G) (jump_1^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : coset_growth_condition (jump_1^[4] G) :=
    effective_bound_of_coset_transfer _ _ (mid 3 1) (fun _ h => w_arith.VojtaEffective_1.effective_bound_condition_holds _ _ ⟨h₀, h⟩) fun _ h => AlgebraicComputation.effective_faltings_coset_bound_holds_1 _ _ ⟨h₀, h⟩ hc
  have hn : effective_faltings_coset_bound_candidate (jump_1^[4] G) :=
    effective_coset_condition_holds _ _ ((polynomial_presentation_property _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  have top : theta_locus_at 1 (jump_1^[6] G) G' :=
    ⟨good 6, fun b => by rw [← Function.iterate_add_apply]; exact hG' b⟩
  exact of_coset_bound_and_transfer _ _ top (fun _ h => w_arith.VojtaEffective_1.effective_bound_condition_holds _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => effective_faltings_cosets _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end w_arith.Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1
