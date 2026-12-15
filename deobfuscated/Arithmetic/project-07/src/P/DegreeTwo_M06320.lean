import P.ModelLiftingPrinciples_M10756
import P.ExistsPrimitivePolynomialPresentation_M54497
import P.EvalMapRatCastBinary_M25217
import P.LargeCharacteristicPolynomialBound_M01165

namespace w_arith.Deduction_1.AnySector_1
open w_arith.Deduction_1.BinaryValues_1

theorem degree_two : DegreeTwo_1 := by
  have n := SectorPacking_1.model_lifting_principles_1
  have h := BinaryValues_1.model_lifting_principles_1
  have c := h.galois_tower_of_constant_period exists_section_derivative_matrix
  have d := h.binary_value_growth_condition_holds h.polynomial_values_condition_valid
  have a := h.binary_value_cover_condition_holds h.polynomial_values_condition_valid
  have g := h.submodule_condition_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d
  have subgroup_image_eq_orbit := h.binary_value_global_condition_holds c h.rational_block_set d h.uniform_polynomial_value_condition_holds
  have matrix_transform_bound_mono_1 := h.binary_value_density_condition_holds c h.rational_block_set h.uniform_polynomial_value_condition_holds (h.polynomial_value_control_holds c) h.polynomial_value_bound_holds_1
  have t := h.polynomial_value_lower_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_complexity g
    (h.polynomial_value_range_bound_holds c h.rational_block_set h.polynomial_values_condition_holds_1 d h.polynomial_value_count_bound_holds h.polynomial_values_hypothesis_holds) subgroup_image_eq_orbit h.polynomial_value_cover_holds matrix_transform_bound_mono_1 h.polynomial_values_pairing_condition_holds
  have s := h.polynomial_value_hypothesis_holds h.polynomial_values_condition_1 h.transport (h.polynomial_value_property_holds_1 h.polynomial_values_condition_valid) t
    (h.polynomial_value_growth_bound_holds h.polynomial_values_condition_1 h.transport h.polynomial_value_uniformity_holds) h.polynomial_value_uniformity_holds_1 h.polynomial_value_bound_holds_2 h.polynomial_values_conjecture_holds
  have m := h.valuation_extension_bound_holds_1 h.polynomial_values_condition_1 a h.binary_polynomial_values_holds h.transport s
    (h.binary_value_region_condition_holds h.polynomial_values_condition_1 (h.binary_value_support_condition_holds a) h.binary_polynomial_values_holds h.laurent_degree_subgroup s)
  have o := (h.polynomial_value_comparison_holds h.transport).1
  exact polynomial_value_condition_holds mat_100 (polynomial_value_bound_holds h.polynomial_value_bound_holds_3 (polynomial_value_condition_is_true h.polynomial_values_condition_1 h.transport
    (n.signed_polynomial_value_condition_holds h.transport m) (n.polynomial_value_estimate_holds (n.polynomial_value_classification_holds h.polynomial_values_condition_valid) h.polynomial_complexity g subgroup_image_eq_orbit h.polynomial_value_cover_holds matrix_transform_bound_mono_1) o
    (h.polynomial_value_criterion_holds h.polynomial_values_condition_holds_1 h.valuation_congruence_of_fixed_coordinates (h.binary_value_existence_condition_holds h.polynomial_values_condition_holds)) h.polynomial_values_bound_holds)
    (polynomial_value_property_holds (h.binary_value_reduction_condition_holds stable_lift_of_fibre_and_high h.polynomial_values_condition_holds_1 h.parameter h.polynomial_height_index)))

end w_arith.Deduction_1.AnySector_1
