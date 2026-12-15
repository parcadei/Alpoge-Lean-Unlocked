import P.PropertyOfIntegralMatrixWitness_M40937
import P.HomogeneousRelationOrGradientHeightBou_M28860
import P.SharpAbcReduction_M33243

namespace w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses

theorem polynomial_cost_le_iterate (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (a : ℕ) {i j : ℕ} (h : i ≤ j) (b : ℕ) : hom_congruence_of_trace_nondegenerate a i b ≤ hom_congruence_of_trace_nondegenerate a j b :=
  ((exists_bihomogeneous_coordinates a).2.2 _ (exists_bihomogeneous_coordinates a).1).1 _ _ b b (Nat.pow_le_pow_right (by norm_num) h) le_rfl

theorem stable_lift_formula_reduction (s : One.MatrixChoicePrinciples) (span : SeparatingFormFamily.polynomial_elimination_condition_70) (bounded : bombieri_lang_height_conjecture_1) (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds)
    (aux : fraction_generator_mv_polynomial_condition) (h_loc_24002 : polynomial_substitution_condition_2) (tensor : mv_polynomial_criterion_2)
    (point : ∀ a, StableLiftFamily (hom_congruence_of_trace_nondegenerate a 4) (arithmetic_polynomial_condition_14 a)) (formula : ∀ a, StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a)) {i : ℕ}
    (hi : 8 ≤ i) (a : ℕ) : arithmetic_polynomial_bound_3 a (hom_congruence_of_trace_nondegenerate a i) :=
  One.matrix_choice_of_polynomial_elimination s span bounded exists_bihomogeneous_coordinates aux h_loc_24002 tensor (point a _ (polynomial_cost_le_iterate exists_bihomogeneous_coordinates a (by norm_num)))
    (formula a _ fun _ => le_rfl) _ (polynomial_cost_le_iterate exists_bihomogeneous_coordinates a hi)

structure IntegralMatrixCriteria : Prop where
  exists_finsupp_finite_place_exponents : IntegralMatrixWitness number_field_polynomial_condition_1
  curve_equation_bounds : IntegralMatrixWitness quotient_size_bounds_deriv_and_jacobian
  quot : number_field_substitution_condition
  gradient : polynomial_condition_of_monotone_bounds
  filtered_piece_le_homogeneous_image : polynomial_integrality_of_integral_coordinates
  exists_quotient_derivation_of_etale : arithmetic_evaluation_condition
  point : homogeneous_ratio_condition
  absolute_value_extension_estimate : arithmetic_height_property
  field : coefficient_condition_of_siegel_generator_step
  dual : arithmetic_relation_condition_1
  height_bound_of_error_estimate : arithmetic_polynomial_bound_49

theorem rational_log_height_bound (s : BihomogeneousHeightBounds) (t : IntegralMatrixCriteria) (zeros : IntegralPolynomialCoordinates.homogeneous_mem_span_of_common_zeros) (dual : number_field_arithmetic_condition_7)
    (ext : FieldExtensionData.absolute_value_valuation_condition_1) (sum : AffineRatioCover.number_field_polynomial_bound_10) (count : AffineRatioCover.arithmetic_mv_polynomial_condition_1)
    (frames : local_polynomial_bound_1) : arithmetic_polynomial_condition_31 ∧ homogeneous_relation_or_log_height_bound :=
  ⟨t.height_bound_of_error_estimate dual ext _ _ (t.dual s.exists_bihomogeneous_coordinates sum count t.curve_equation_bounds s.kernel s.parameters t.point t.absolute_value_extension_estimate t.field t.quot frames),
    t.exists_quotient_derivation_of_etale s.exists_bihomogeneous_coordinates t.exists_finsupp_finite_place_exponents t.quot t.gradient (t.filtered_piece_le_homogeneous_image zeros) frames⟩

end w_arith.V.CoprimeSumHypotheses
