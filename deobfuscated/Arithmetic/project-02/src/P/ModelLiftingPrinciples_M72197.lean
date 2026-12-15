import P.Closed_M03875

namespace w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
open Order

def finite_bound_condition_1 : Prop := BoundedIntegralPolynomialData → finite_norm_bound_2

def absolute_value_extension_condition_1 : Prop := finite_norm_bound_2 → polynomial_atlas_index_condition

def finite_type_condition_11 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_condition_2 → finite_norm_bound_2 → norm_bound_on_finite_sets

def path_hypothesis : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_condition → finite_norm_bound_2 → norm_bound_on_finite_sets → finite_norm_bound

def edge_condition : Prop := finite_norm_condition → permutation_induction_by_adjacent_swaps → finite_norm_bound_2 → polynomial_atlas_index_condition → finite_norm_bound → finite_sum_norm_condition

def comparison_condition : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_bound_2 → field_extension_parameter_condition

def kobayashi_chain_of_valuation_growth : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → normalized_group_weight_for_all_degrees → finite_norm_bound_2 → field_extension_parameter_condition → ProjectiveKobayashiChain

def auxiliary_bound_condition_8 : Prop := normalized_group_weight_for_all_degrees → finite_norm_bound_2 → ProjectiveKobayashiChain → block_normal_form_eq_of_periodic_reduction

def uniform_bound_condition_4 : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_bound_2 → field_extension_parameter_condition → finite_norm_condition_3

def combinatorial_hypothesis : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_bound_2 → ProjectiveKobayashiChain → finite_norm_condition_3 → card_eq_iff_closed

def compatibility_condition_9 : Prop := finite_norm_bound_2 → polynomial_atlas_index_condition → ProjectiveKobayashiChain → finite_product_norm_condition

def prime_absolute_value_hypothesis : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → finite_norm_bound_2 → ProjectiveKobayashiChain → finite_norm_condition_3 → bou_100

def growth_bound_condition_2 : Prop := finite_norm_bound_2 → ProjectiveKobayashiChain → norm_sum_condition_1

def degree_bound_condition : Prop := BoundedIntegralPolynomialData → PolynomialIdentityWitness → normalized_group_weight_for_all_degrees → finite_norm_bound_2 → ProjectiveKobayashiChain → norm_comparison_property

def valuative_reduction_condition : Prop := normalized_group_weight_for_all_degrees → finite_norm_bound_2 → block_normal_form_eq_of_periodic_reduction → norm_sum_condition_1 → norm_comparison_property → LocalDivisorSpaces

def coefficient_bound_condition : Prop := finite_family_norm_condition → normalized_group_weight_for_all_degrees → finite_norm_bound_2 → polynomial_atlas_index_condition → ProjectiveKobayashiChain → exists_invariant_alternating_defect

def effective_bound_condition_7 : Prop := BoundedIntegralPolynomialData → finite_norm_bound_2 → polynomial_atlas_index_condition → uniform_norm_estimate

def basis_bound_condition : Prop := normalized_group_weight_for_all_degrees → finite_norm_bound_2 → polynomial_atlas_index_condition → ProjectiveKobayashiChain → norm_sum_condition_1 → exists_invariant_alternating_defect → uniform_norm_estimate → finite_norm_comparison

structure ModelLiftingPrinciples : Prop where
  compatibility_condition_15 : finite_bound_condition_1
  number_field_abs_val_condition_1 : absolute_value_extension_condition_1
  supplementary_condition : finite_type_condition_11
  structural_condition_18 : path_hypothesis
  main_hypothesis : edge_condition
  least : comparison_condition
  chain : kobayashi_chain_of_valuation_growth
  auxiliary_condition_22 : auxiliary_bound_condition_8
  filtered_finite_place_log_norm_sum : uniform_bound_condition_4
  system_condition : combinatorial_hypothesis
  compatibility_condition_27 : compatibility_condition_9
  fix : prime_absolute_value_hypothesis
  auxiliary_condition_6 : growth_bound_condition_2
  reduction_condition_1 : degree_bound_condition
  twist : valuative_reduction_condition
  basic_condition_2 : coefficient_bound_condition
  comparison_condition_8 : effective_bound_condition_7
  auxiliary_hypothesis_19 : basis_bound_condition

structure CarryLiftHypotheses : Prop where
  translation_bound_of_steps : finite_norm_bound_2
  carry : polynomial_atlas_index_condition
  lift : finite_sum_norm_condition
  system_condition : card_eq_iff_closed
  flat : finite_product_norm_condition
  fix : bou_100
  twist : LocalDivisorSpaces
  group : finite_norm_comparison

theorem carry_lift_of_model_lifting (o : Order.ModelLiftingPrinciples) (h : ModelLiftingPrinciples) : CarryLiftHypotheses := by
  have normalForm := o.normalForm
  have branch := o.branch normalForm
  have compatibility_condition_28 := o.compatibility_condition_28 normalForm branch (o.height_one_prime_tower normalForm branch)
  have auxiliary_condition_15 := o.auxiliary_condition_15 normalForm branch
  have finite_index_condition_8 := o.finite_index_condition_8
  have finite_coordinate_condition_6 := o.finite_coordinate_condition_6
  have initial_condition_8 := o.initial_condition_8 o.finite_real_family
  have compatibility_condition_15 : finite_norm_bound_2 := h.compatibility_condition_15 normalForm
  have number_field_abs_val_condition_1 : polynomial_atlas_index_condition := h.number_field_abs_val_condition_1 compatibility_condition_15
  have supplementary_condition : norm_bound_on_finite_sets := h.supplementary_condition normalForm branch auxiliary_condition_15 compatibility_condition_15
  have structural_condition_18 : finite_norm_bound := h.structural_condition_18 normalForm branch finite_index_condition_8 compatibility_condition_15 supplementary_condition
  have main_hypothesis : finite_sum_norm_condition := h.main_hypothesis finite_index_condition_8 finite_coordinate_condition_6 compatibility_condition_15 number_field_abs_val_condition_1 structural_condition_18
  have least : field_extension_parameter_condition := h.least normalForm branch compatibility_condition_15
  have chain : ProjectiveKobayashiChain := h.chain normalForm branch compatibility_condition_28 compatibility_condition_15 least
  have auxiliary_condition_22 : block_normal_form_eq_of_periodic_reduction := h.auxiliary_condition_22 compatibility_condition_28 compatibility_condition_15 chain
  have filtered_finite_place_log_norm_sum : finite_norm_condition_3 := h.filtered_finite_place_log_norm_sum normalForm branch compatibility_condition_15 least
  have system_condition : card_eq_iff_closed := h.system_condition normalForm branch compatibility_condition_15 chain filtered_finite_place_log_norm_sum
  have compatibility_condition_27 : finite_product_norm_condition := h.compatibility_condition_27 compatibility_condition_15 number_field_abs_val_condition_1 chain
  have fix : bou_100 := h.fix normalForm branch compatibility_condition_15 chain filtered_finite_place_log_norm_sum
  have auxiliary_condition_6 : norm_sum_condition_1 := h.auxiliary_condition_6 compatibility_condition_15 chain
  have reduction_condition_1 : norm_comparison_property := h.reduction_condition_1 normalForm branch compatibility_condition_28 compatibility_condition_15 chain
  have twist : LocalDivisorSpaces := h.twist compatibility_condition_28 compatibility_condition_15 auxiliary_condition_22 auxiliary_condition_6 reduction_condition_1
  have basic_condition_2 : exists_invariant_alternating_defect := h.basic_condition_2 initial_condition_8 compatibility_condition_28 compatibility_condition_15 number_field_abs_val_condition_1 chain
  have comparison_condition_8 : uniform_norm_estimate := h.comparison_condition_8 normalForm compatibility_condition_15 number_field_abs_val_condition_1
  have auxiliary_hypothesis_19 : finite_norm_comparison := h.auxiliary_hypothesis_19 compatibility_condition_28 compatibility_condition_15 number_field_abs_val_condition_1 chain auxiliary_condition_6 basic_condition_2 comparison_condition_8
  exact ⟨compatibility_condition_15, number_field_abs_val_condition_1, main_hypothesis, system_condition, compatibility_condition_27, fix, twist, auxiliary_hypothesis_19⟩

end w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds
