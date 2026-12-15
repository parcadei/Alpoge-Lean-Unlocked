import P.EdgeEmbeddingCompatible_M87657

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
open Order FiniteGroupBounds

structure CMFieldProperties_1 : Prop where
  normalForm : BoundedIntegralPolynomialData
  branch : PolynomialIdentityWitness
  compatibility_condition_28 : normalized_group_weight_for_all_degrees
  initial_condition_8 : finite_family_norm_condition
  finite_index_condition_8 : finite_norm_condition
  finite_coordinate_condition_6 : permutation_induction_by_adjacent_swaps
  compatibility_condition_15 : finite_norm_bound_2
  number_field_abs_val_condition_1 : polynomial_atlas_index_condition
  structural_condition_18 : finite_norm_bound
  chain : ProjectiveKobayashiChain
  auxiliary_condition_22 : block_normal_form_eq_of_periodic_reduction
  filtered_finite_place_log_norm_sum : finite_norm_condition_3
  reduction_condition_1 : norm_comparison_property
  comparison_condition_8 : uniform_norm_estimate

def resolution_base_condition : Prop := CMFieldProperties_1 → finite_filter_condition

def ideal_bound_condition_3 : Prop := CMFieldProperties_1 → finite_filter_condition_3

def uniform_bound_hypothesis : Prop := CMFieldProperties_1 → finite_filter_condition → finite_filter_condition_3 → finite_filter_condition_2

def existence_condition_10 : Prop := CMFieldProperties_1 → not_closed_of_distinct_loops

def structural_bound_condition : Prop := CMFieldProperties_1 → finite_filter_condition → finite_filter_hypothesis

def structural_condition_7 : Prop := CMFieldProperties_1 → finite_family_limit_condition

def global_hypothesis_2 : Prop := CMFieldProperties_1 → finite_family_limit_condition → finite_filter_property

def effective_bound_condition_5 : Prop := CMFieldProperties_1 → finite_family_filter_condition

def existence_condition_8 : Prop := CMFieldProperties_1 → finite_index_filter_condition_1

def uniform_bound_condition_3 : Prop := CMFieldProperties_1 → finite_family_limit_condition → finite_index_filter_condition_1 → filter_finiteness_condition

structure ModelLiftingPrinciples : Prop where
  erase : resolution_base_condition
  finite_family_bound_14 : ideal_bound_condition_3
  finset_index_eq : uniform_bound_hypothesis
  nat_list_eq : existence_condition_10
  finite_set_condition_11 : structural_bound_condition
  finite_nat_bound_eq : structural_condition_7
  finite_group_condition_3 : global_hypothesis_2
  index_condition_3 : effective_bound_condition_5
  finite_type_identity : existence_condition_8
  finite_norm_bound_11 : uniform_bound_condition_3

structure FiniteFilterLaws : Prop where
  erase : finite_filter_condition
  finset_index_eq : finite_filter_condition_2
  nat_list_eq : not_closed_of_distinct_loops
  finite_set_condition_11 : finite_filter_hypothesis
  finite_group_condition_3 : finite_filter_property
  index_condition_3 : finite_family_filter_condition
  finite_norm_bound_11 : filter_finiteness_condition

theorem ModelLiftingPrinciples.top (h : ModelLiftingPrinciples) (differential_membership_iff : CMFieldProperties_1) : FiniteFilterLaws := by
  have erase : finite_filter_condition := h.erase differential_membership_iff
  have finite_family_bound_14 : finite_filter_condition_3 := h.finite_family_bound_14 differential_membership_iff
  have finset_index_eq : finite_filter_condition_2 := h.finset_index_eq differential_membership_iff erase finite_family_bound_14
  have nat_list_eq : not_closed_of_distinct_loops := h.nat_list_eq differential_membership_iff
  have finite_set_condition_11 : finite_filter_hypothesis := h.finite_set_condition_11 differential_membership_iff erase
  have finite_nat_bound_eq : finite_family_limit_condition := h.finite_nat_bound_eq differential_membership_iff
  have finite_group_condition_3 : finite_filter_property := h.finite_group_condition_3 differential_membership_iff finite_nat_bound_eq
  have index_condition_3 : finite_family_filter_condition := h.index_condition_3 differential_membership_iff
  have finite_type_identity : finite_index_filter_condition_1 := h.finite_type_identity differential_membership_iff
  have finite_norm_bound_11 : filter_finiteness_condition := h.finite_norm_bound_11 differential_membership_iff finite_nat_bound_eq finite_type_identity
  exact ⟨erase, finset_index_eq, nat_list_eq, finite_set_condition_11, finite_group_condition_3, index_condition_3, finite_norm_bound_11⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.FiniteGroupActions
