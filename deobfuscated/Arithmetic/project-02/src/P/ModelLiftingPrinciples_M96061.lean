import P.ExistsJointModularModel_M91539

namespace w_arith.dyadic_derivation_condition

def valuation_extension_reduction_1 : Prop := bombieri_lang_hypothesis_2 → bombieri_lang_condition_2 → bombieri_lang_conjecture_3

def differential_pair_span_of_algebraic_reduction : Prop := bombieri_lang_conjecture_3 → valuation_unit_polynomial_factorization

def core_hypothesis_2 : Prop := valuation_unit_polynomial_factorization → exists_weighted_operator_degree_bound → finite_pair_condition

def local_degree_bound_1 : Prop := finite_pair_condition → global_valuation_condition

def auxiliary_core_condition : Prop := global_valuation_condition → polynomial_bound_hypothesis → polynomial_identity_condition

def jacobian_witness_of_valuation_and_bounds : Prop := global_valuation_condition → polynomial_bound_hypothesis → bombieri_lang_conjecture_11

def coordinate_comparison_condition : Prop := bombieri_lang_conjecture → bombieri_lang_conjecture_10 → bombieri_lang_property → bombieri_lang_conjecture_11 → bombieri_lang_statement

def bombieri_lang_variant_of_frames_and_identity : Prop := Fra_100 → polynomial_identity_condition → bombieri_lang_statement → bombieri_lang_variant

def core_growth_condition_1 : Prop := bombieri_lang_variant → projective_point_lift_away_from_polynomial → bombieri_lang_condition_3

def homogeneous_separator_of_bombieri_lang : Prop := bombieri_lang_condition_3 → exists_homogeneous_separator_3

def bombieri_lang_bound_of_homogeneous_separator : Prop := exists_homogeneous_separator_3 → bombieri_lang_conjecture_12

structure ModelLiftingPrinciples : Prop where
  galois_valuation : bombieri_lang_hypothesis_2
  intermediate_valuation_2 : bombieri_lang_condition_2
  intermediate_field_polynomial_law : valuation_extension_reduction_1
  dedekind_field_condition_holds_6 : differential_pair_span_of_algebraic_reduction
  intermediate_field_valuation_4 : exists_weighted_operator_degree_bound
  retraction : core_hypothesis_2
  localFrame : local_degree_bound_1
  evaluation : polynomial_bound_hypothesis
  compactness : bombieri_lang_conjecture
  number_field_valuation_6 : bombieri_lang_conjecture_10
  integer_condition_4 : bombieri_lang_property
  polynomial_identity_condition_holds : auxiliary_core_condition
  valuation_matrix_condition_8 : jacobian_witness_of_valuation_and_bounds
  absolute_value_condition_23 : coordinate_comparison_condition
  number_field_polynomial_3 : bombieri_lang_variant_of_frames_and_identity
  intermediate_field_polynomial : projective_point_lift_away_from_polynomial
  bombieri_lang_condition_holds_3 : core_growth_condition_1
  bombieri_lang_condition_holds_2 : homogeneous_separator_of_bombieri_lang
  bombieri_lang_conjecture_holds_1 : bombieri_lang_bound_of_homogeneous_separator

theorem dyadic_derivation_of_model_lifting (s : ModelLiftingPrinciples) (frames : Fra_100) : bombieri_lang_condition_3 ∧ exists_homogeneous_separator_3 ∧ bombieri_lang_conjecture_12 := by
  have galois_valuation : bombieri_lang_hypothesis_2 := s.galois_valuation
  have intermediate_valuation_2 : bombieri_lang_condition_2 := s.intermediate_valuation_2
  have intermediate_field_polynomial_law : bombieri_lang_conjecture_3 := s.intermediate_field_polynomial_law galois_valuation intermediate_valuation_2
  have dedekind_field_condition_holds_6 : valuation_unit_polynomial_factorization := s.dedekind_field_condition_holds_6 intermediate_field_polynomial_law
  have intermediate_field_valuation_4 : exists_weighted_operator_degree_bound := s.intermediate_field_valuation_4
  have retraction : finite_pair_condition := s.retraction dedekind_field_condition_holds_6 intermediate_field_valuation_4
  have localFrame : global_valuation_condition := s.localFrame retraction
  have evaluation : polynomial_bound_hypothesis := s.evaluation
  have compactness : bombieri_lang_conjecture := s.compactness
  have number_field_valuation_6 : bombieri_lang_conjecture_10 := s.number_field_valuation_6
  have integer_condition_4 : bombieri_lang_property := s.integer_condition_4
  have polynomial_identity_condition_holds : polynomial_identity_condition := s.polynomial_identity_condition_holds localFrame evaluation
  have valuation_matrix_condition_8 : bombieri_lang_conjecture_11 := s.valuation_matrix_condition_8 localFrame evaluation
  have absolute_value_condition_23 : bombieri_lang_statement := s.absolute_value_condition_23 compactness number_field_valuation_6 integer_condition_4 valuation_matrix_condition_8
  have number_field_polynomial_3 : bombieri_lang_variant := s.number_field_polynomial_3 frames polynomial_identity_condition_holds absolute_value_condition_23
  have intermediate_field_polynomial : projective_point_lift_away_from_polynomial := s.intermediate_field_polynomial
  have bombieri_lang_condition_holds_3 : bombieri_lang_condition_3 := s.bombieri_lang_condition_holds_3 number_field_polynomial_3 intermediate_field_polynomial
  have bombieri_lang_condition_holds_2 : exists_homogeneous_separator_3 := s.bombieri_lang_condition_holds_2 bombieri_lang_condition_holds_3
  have bombieri_lang_conjecture_holds_1 : bombieri_lang_conjecture_12 := s.bombieri_lang_conjecture_holds_1 bombieri_lang_condition_holds_2
  exact ⟨bombieri_lang_condition_holds_3, bombieri_lang_condition_holds_2, bombieri_lang_conjecture_holds_1⟩

end w_arith.dyadic_derivation_condition
