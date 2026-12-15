module
public import P.ResidueEvaluationCondition_M28601

@[expose] public section

namespace w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion

theorem polynomial_conditions_combined (exists_bihomogeneous_coordinates : residue_evaluation_condition) (remainder : residue_polynomial_degree_condition) (roots : polynomial_relation_of_degree_condition) (encoding : polynomial_relation_condition_9)
    (spanning : polynomial_extension_condition_18) (h_arg_2686 : polynomial_growth_condition) (integral : residue_polynomial_coefficient_condition)
    (clause : degree_condition_of_residue_evaluation) (witness : triangular_series_condition) (polynomial_size_estimate_2 : residue_specialization_condition) (valid : integral_extension_of_siegel_generator_step) :
    w_arith.V.CoprimeSumHypotheses.integral_norm_condition_1 := fun a G G' h =>
  ⟨witness exists_bihomogeneous_coordinates encoding spanning (clause exists_bihomogeneous_coordinates (roots remainder) h_arg_2686 integral) a G G' h,
    valid (roots remainder) polynomial_size_estimate_2 a G G' h⟩

end w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.number_field_polynomial_criterion
