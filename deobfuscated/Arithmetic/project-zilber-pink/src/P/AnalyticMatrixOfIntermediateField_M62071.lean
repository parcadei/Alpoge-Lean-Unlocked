import P.ExistsIntegralRegularRepresentation_M83219
import P.ExistsPullbackGraphSubgroup_M34613
import P.ValuationConditionOfHeights_M71212

set_option autoImplicit false
namespace ArithmeticMatrix.Sc
theorem analytic_matrix_of_intermediate_field (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (gp : even_theta_relations_condition_5) :
    analytic_matrix_condition_4 → tagged_matrix_analytic_condition → local_conjugate_weight_compatibility → analytic_matrix_condition_6 := analytic_matrix_of_field_criterion a y (exponential_coordinate_list.analytic_action_of_algebraic_data a) d t lc period_lattice_transform al weighted_projectors_mul_inverse gp (PolynomialSubstitution_15.den a y weighted_projectors_mul_inverse) (PolynomialSubstitution_15.valuation_condition_of_heights a y weighted_projectors_mul_inverse) (PolynomialSubstitution_15.imaginary_coordinates_transform a weighted_projectors_mul_inverse)
end ArithmeticMatrix.Sc
