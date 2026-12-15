import P.LocalSubgroupData_M31581
import P.BlockMatrixCommutatorEq_M27434

set_option autoImplicit false
namespace PolynomialMethods.prime_finset_condition_6.LieSubmodules
variable {F G : Sc}
theorem weighted_derivative_sequence (h : domain_vector_condition F G) (lin : intermediate_field_elimination_condition_1 F) (is_semisimple_ad_of_commuting : rel_101 F) : is_admissible_sequence G := admissible_sequence_of_generator_bounds h.1 h.2 lin is_semisimple_ad_of_commuting
theorem block_perturbation_estimate (aut : SiegelGeometry.F.zilber_pink_height_bound_13) (h : domain_vector_condition F G) (lin : intermediate_field_elimination_condition_1 F) (power_series_lift_comparison : intermediate_field_continuity_condition_3 F) (tor : rational_box_arithmetic_condition F) : matrix_extension_condition_4 G :=
  intermediate_field_matrix_bound aut h.1 h.2 lin (fun R n M l x b c => (power_series_lift_comparison R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end PolynomialMethods.prime_finset_condition_6.LieSubmodules
