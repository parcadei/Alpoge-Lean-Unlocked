module

public import P.AdmissibleHeightParameters_M54509

@[expose] public section

noncomputable section

namespace w_arith.E.ArithmeticHypotheses

def core_comparison_condition : Prop :=
  decode_assignment ∧ double_block_equiv ∧ sublattice_degree_inequalities ∧ singleton_height_bound_iff ∧ extended_lie_algebra ∧ singleton_height_prime_set_condition ∧ lie_word_functionals ∧ maximal_valuation_difference ∧ has_prescribed_valuation_weights_1 ∧ number_field_prime_condition ∧ weighted_residue_transform ∧ finite_encoding_bound ∧ analytic_function_subring

theorem rational_matrix_condition_of_etale_solutions : prime_weight_condition := fun h A P y w v e r b wed_100 hr hl hd => h _ (A.map_105 P y) w v e r b wed_100 hr hl hd

theorem residue_comparison_of_prime_conditions (e1 : decode_assignment) (e2 : double_block_equiv) (ist_101 : sublattice_degree_inequalities) (tez_100 : multivariate_elimination_hypothesis) (mk : extended_lie_algebra) (exists_homogeneous_monomial_sum : singleton_height_prime_set_condition) (dot_product_singleton_words : lie_word_functionals_of_exponents) (r1 : maximal_valuation_difference)
    (r2 : prescribed_valuation_weights_of_polynomial_data) (mul_le_small_rpow : number_field_prime_condition) (integral_field_realization_norm_of_coords : weighted_residue_transform) (exists_bezout_on_zero_locus : controlled_product_condition) : core_comparison_condition :=
  have w := tez_100 ist_101
  have n := exists_bezout_on_zero_locus mul_le_small_rpow integral_field_realization_norm_of_coords
  ⟨e1, e2, ist_101, w, mk, exists_homogeneous_monomial_sum, dot_product_singleton_words mk ist_101 w, r1, r2 r1, mul_le_small_rpow, integral_field_realization_norm_of_coords, n, rational_matrix_condition_of_etale_solutions n⟩

end w_arith.E.ArithmeticHypotheses
