import P.PairedIntegralsEqDiagonal_M14733

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open Cone OppositeUnipotentFactorization

def differential_valuation_condition_1 : Prop := EquivariantRadialContraction → meromorphic_continuity_condition_1 → CoreHypotheses → system_principle System.EquivariantRadialContraction → sign_exponent_encoding_over_fg_subring → valuation_differential_condition →
    projective_family_differential_condition → effective_form_and_divisor_rigidity → system_principle System.system_admissible

def core_arithmetic_condition_2 : Prop := DenseRationalPlaceSystem.number_field_absolute_value_condition_12 → polynomial_system_property → system_principle System.EquivariantRadialContraction → system_principle System.DifferentialExactness →
    function_field_height_of_differential_exactness (fun s => ack 18 (s + 5)) → valuation_derivation_condition_2 → sharp_mordell_bound_with_ack ∧ sharp_mordell_count_condition

theorem differential_valuation_transfer (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (differential_family_estimate_2 : meromorphic_continuity_condition_1) (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (cells : CoreHypotheses)
    (exists_universal_chart_overlap : polynomial_system_property) (base_hypothesis_5 : system_principle System.EquivariantRadialContraction) (square_corner_bounds_reindex : sign_exponent_encoding_over_fg_subring) (uniform_bound_of_projective_generators_1 : valuation_differential_condition)
    (tower_1 : projective_family_differential_condition) (integral_finset_of_finite_data : effective_form_and_divisor_rigidity) (weights : differential_valuation_condition_1) (filtered_piece_le_homogeneous_image : system_extension_property)
    (height : function_field_height_of_differential_exactness fun s => ack 18 (s + 5)) (h_arg_5889 : valuation_derivation_condition_2) (last : core_arithmetic_condition_2) :
    sharp_mordell_bound_with_ack ∧ sharp_mordell_count_condition :=
  last sums_1 exists_universal_chart_overlap base_hypothesis_5 (fun g S Q co cell hg h => filtered_piece_le_homogeneous_image Q (base_hypothesis_5 g S Q co cell hg h)
    (weights exists_bihomogeneous_coordinates differential_family_estimate_2 cells base_hypothesis_5 square_corner_bounds_reindex uniform_bound_of_projective_generators_1 tower_1 integral_finset_of_finite_data g S Q co cell hg h)) height h_arg_5889

end w_arith.PolynomialLinearAlgebra_1.Genus_1
