import P.IsIntegralOfPrimeLocalTests_M51818

namespace ProjectiveVarieties_1.K

structure LocalMatrixCriteria : Prop where
  loc : Local_1
  matrix_finset_eq : local_test_absolute_valuation_condition
  linear_independence_eq_1 : Local_1 → MixedIndexAxioms
  real_submodule_eq : absolute_value_valuation_condition
  extend : Local_1 → MixedIndexAxioms → absolute_value_valuation_condition → bombieri_lang_height_hypothesis
  exists_nearest_predecessor_tree : absolute_value_compatibility_6
  supported_relation_weight : local_test_absolute_valuation_condition → absolute_value_compatibility_6 → valuation_family_condition
  det_ne_zero_and_exists_bounded_forms : abs_value_valuation_compatibility_2
  ring_identity_eq_1 : local_test_absolute_valuation_condition → abs_value_valuation_compatibility_2 → local_test_absolute_value_compatibility
  polynomial_comparison_eq : absolute_value_valuation_condition_2
  invariant : local_test_absolute_valuation_condition → local_test_absolute_value_compatibility → absolute_value_valuation_condition_2 → orbit_label_condition
  aux_polynomial_identity_eq : Local_1 → local_test_absolute_valuation_condition → MixedIndexAxioms → absolute_valuation_compatibility_4
  tensor : local_test_absolute_valuation_condition → bombieri_lang_height_hypothesis → valuation_family_condition → orbit_label_condition → absolute_valuation_compatibility_4 → abs_value_valuation_compatibility
  split : Local_1 → MixedIndexAxioms → absolute_value_valuation_condition → MatrixSplittingConditions

structure rational_shadow_condition : Prop where
  loc : Local_1
  matrix_finset_eq : local_test_absolute_valuation_condition
  linear_independence_eq_1 : MixedIndexAxioms
  tensor : abs_value_valuation_compatibility
  split : MatrixSplittingConditions

theorem rational_shadow_of_local_matrix_criteria (q : LocalMatrixCriteria) : rational_shadow_condition :=
  have h_loc_10724 := q.loc
  have h_loc_17251 := q.matrix_finset_eq
  have h_loc_17990 := q.linear_independence_eq_1 h_loc_10724
  have h_loc_18690 := q.real_submodule_eq
  have h_loc_12412 := q.extend h_loc_10724 h_loc_17990 h_loc_18690
  have h_loc_602 := q.exists_nearest_predecessor_tree
  have h_loc_24012 := q.supported_relation_weight h_loc_17251 h_loc_602
  have h_loc_23003 := q.det_ne_zero_and_exists_bounded_forms
  have h_loc_2573 := q.ring_identity_eq_1 h_loc_17251 h_loc_23003
  have h_loc_17321 := q.polynomial_comparison_eq
  have h_loc_8767 := q.invariant h_loc_17251 h_loc_2573 h_loc_17321
  have h_loc_4720 := q.aux_polynomial_identity_eq h_loc_10724 h_loc_17251 h_loc_17990
  have h_loc_18324 := q.tensor h_loc_17251 h_loc_12412 h_loc_24012 h_loc_8767 h_loc_4720
  have h_loc_667 := q.split h_loc_10724 h_loc_17990 h_loc_18690
  ⟨h_loc_10724, h_loc_17251, h_loc_17990, h_loc_18324, h_loc_667⟩

end ProjectiveVarieties_1.K
