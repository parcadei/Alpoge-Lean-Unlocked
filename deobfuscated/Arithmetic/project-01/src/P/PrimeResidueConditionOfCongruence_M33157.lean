import P.ModularTruncationStep_M04329
import P.ResidueClassConditionOfResidueWeight_M59664

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1

theorem prime_residue_condition_of_congruence (exists_complementary_rank_minor : last_coordinate_identity) (levels : modular_truncation_step) (comm : has_bounded_residue_weight)
    (the_104 : residue_scale_condition) (exists_integral_tuple_of_valuation_bound : has_residue_weight) (complex_matrix_reduction_consequences : modular_family_condition_1) (standard : modular_parameter_reduction)
    (move : prime_power_residue_action_compatibility) (prime_congruence : block_witt_lift_support_condition) : modular_prime_condition_14 :=
  fun lim => standard (complex_matrix_reduction_consequences lim exists_complementary_rank_minor (levels move prime_congruence) (residue_class_condition_of_residue_weight comm the_104 exists_integral_tuple_of_valuation_bound))

end w_arith.AllDegreesForm_1.ExactFibreBounds
