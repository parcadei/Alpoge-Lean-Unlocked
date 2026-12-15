import P.MeasureBoundCondition_M98351
import P.PrimeNormCondition_M71003
import P.PrimePairWeightBound_M62008
import P.PrimeConditionOverNumberFields_M89617

namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open w_arith.AllDegreesForm_1.NumberFieldPrimeSets

theorem global_pairing_comparison (sums_1 : measure_bound_condition) (h_arg_2395 : local_meet_comparison) (step : number_field_norm_bound_1) (extension : bounded_coordinate_comparison)
    (invariant : prime_distribution_condition) (lipschitz : prime_norm_condition_2) (indicator : scaled_residue_weight_identity) (h_arg_7847 : arithmetic_prime_condition_2)
    (configuration_mem_of_cases : residue_value_join_meet_inequality) (weight_sequence_bounds : arithmetic_prime_bound_1) (difference_eq_sum_self_pairings : prime_counting_condition_2) (cross : arithmetic_prime_selection)
    (h_arg_6961 : prime_pair_weight_bound_1) (triangle : prime_pair_weight_triangle) (index : number_field_prime_hypothesis_2)
    (exists_of_small_exception : bounded_integer_labels_data_nonempty) (height : ideal_counting_bound) (reduction : prime_condition_over_number_fields_1) (local_exponent_sum_sub_correction : finite_prime_family_condition)
    (h_arg_5557 : prime_distribution_hypothesis_1) (level : prime_counting_condition) : number_field_prime_condition_28 := fun A =>
  { nonneg := by norm_num
    box := ⟨sums_1 A, h_arg_2395 A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, h_arg_7847 A, configuration_mem_of_cases A, weight_sequence_bounds A, difference_eq_sum_self_pairings A, cross A⟩
    len := ⟨h_arg_6961 A, triangle A, index A⟩
    has_100 := ⟨exists_of_small_exception A, @height A, @reduction A, @local_exponent_sum_sub_correction A, @h_arg_5557 A, @level A⟩ }

end w_arith.AllDegreesForm_1.EquivariantRadialContraction
