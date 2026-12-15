module
public import P.PolynomialConsequenceOfRelations_M87580
public import P.RatCastMatrixMul_M39104
public import P.HomogeneousOfBihomogeneous_M60698
public import P.ThetaPeriodShift_M52645
public import P.ThetaFrequencyTermZero_M50135
public import P.MvPolynomialRelation_M17833
public import P.ComplexMatrixPolynomialProperty_M72391
public import P.NatMatrixPolynomialIdentity_M67250
public import P.MatrixPolynomialRelation_M73308
public import P.PolynomialRelationConditionIsSatisfied_M79154
public import P.RatCastMatrixMul_M31554
public import P.DifferentiablePolynomialEstimate_M67054
public import P.PlaneInterpolationBound_M16194
public import P.EvalSmulOfHomogeneousTernary_M95455
public import P.ComplementaryMinorMatrixIdentity_M61377

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

theorem arithmetic_polynomial_of_auxiliary_conditions (h_loc_2340 : level_two_theta_cone_by_homogeneous_equations)
    (hBD : polynomial_relation_condition_28) (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    (h_arg_2105 : differential_continuity_hypothesis_3) (h_arg_9759 : arithmetic_measure_condition_2)
    (h_arg_1328 : polynomial_atlas_condition_10) : polynomial_condition_over_number_field_1 :=
  polynomial_consequence_of_relations complex_matrix_polynomial_property differentiable_polynomial_estimate
    finite_matrix_polynomial_bound theta_equivalence_of_scaled_period_data
    nat_matrix_polynomial_identity matrix_polynomial_relation_2 smooth_polynomial_relation
    continuous_matrix_polynomial_bound differentiable_polynomial_condition_1
    mv_polynomial_relation_1 polynomial_relation_condition_is_satisfied hBD number_field_measure_condition_holds h_loc_2340
    h_arg_4149 h_arg_6093 h_le_3177 h_arg_14186 h_arg_2105 h_arg_9759 h_arg_1328

theorem arithmetic_of_integral_and_measure (h_loc_2340 : level_two_theta_cone_by_homogeneous_equations)
    (h_loc_22387 : period_relation_integral_continuity_condition) (hCD : independent_theta_polynomial_card_bound)
    (h_arg_4149 : exists_double_period_translation_1) (h_arg_6093 : multivariate_polynomial_condition_2)
    (h_le_3177 : uniformization_differentiability_condition) (h_arg_14186 : smooth_extension_condition)
    (h_arg_2105 : differential_continuity_hypothesis_3) (h_arg_9759 : arithmetic_measure_condition_2)
    (h_arg_1328 : polynomial_atlas_condition_10) : polynomial_condition_over_number_field_1 :=
  arithmetic_polynomial_of_auxiliary_conditions h_loc_2340
    (continuous_measure_polynomial_estimate h_loc_22387 polynomial_measure_condition_holds_3 hCD) h_arg_4149 h_arg_6093 h_le_3177 h_arg_14186
    h_arg_2105 h_arg_9759 h_arg_1328

end w_arith.AbelianHeights_1
