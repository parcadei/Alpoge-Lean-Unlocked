module

public import P.PeriodMatrixIntertwining_M99827

@[expose] public section

noncomputable section

namespace w_arith.E.ArithmeticHypotheses

def prime_weight_structural_hypothesis : Prop :=
  decode_assignment ∧ double_block_equiv ∧ sublattice_degree_inequalities ∧ singleton_height_bound_iff ∧ extended_lie_algebra ∧ singleton_height_prime_set_condition ∧ lie_word_functionals ∧ maximal_valuation_difference ∧ has_prescribed_valuation_weights_1 ∧ represents_uniformized_map ∧ number_field_prime_condition ∧ weighted_residue_transform ∧ finite_encoding_bound ∧ analytic_function_subring

def field_arithmetic_condition_1 : Prop := indexed_polynomial_row ∧ finite_prime_condition_5 ∧ finitary_prime_condition ∧ coordinate_sublattice_2 ∧ prime_weight_condition_4 ∧ section_evaluation_linear ∧ AdmissibleHeightParameters ∧ filtration_degree_additivity ∧ SeparatingCoordinateFamily

theorem prime_weight_estimate_3 : prime_weight_condition := fun h A P y w v e r b wed_100 hr hl hd => h _ (A.map_105 P y) w v e r b wed_100 hr hl hd

theorem residue_transform_of_bezout (e1 : decode_assignment) (e2 : double_block_equiv) (ist_101 : sublattice_degree_inequalities) (tez_100 : multivariate_elimination_hypothesis) (mk : extended_lie_algebra) (exists_homogeneous_monomial_sum : singleton_height_prime_set_condition) (dot_product_singleton_words : lie_word_functionals_of_exponents) (r1 : maximal_valuation_difference)
    (r2 : prescribed_valuation_weights_of_polynomial_data) (mul_le_small_rpow : number_field_prime_condition) (integral_field_realization_norm_of_coords : weighted_residue_transform) (exists_bezout_on_zero_locus : controlled_product_condition) : prime_weight_structural_hypothesis :=
  have w := tez_100 ist_101
  have n := exists_bezout_on_zero_locus mul_le_small_rpow integral_field_realization_norm_of_coords
  have m := dot_product_singleton_words mk ist_101 w
  have r := r2 r1
  ⟨e1, e2, ist_101, w, mk, exists_homogeneous_monomial_sum, m, r1, r, period_matrix_intertwining_2 r m, mul_le_small_rpow, integral_field_realization_norm_of_coords, n, prime_weight_estimate_3 n⟩

theorem core_condition_of_separating_coordinates (spe_100 : indexed_polynomial_row) (h_loc_11365 : finite_prime_condition_5) (finite_prime_condition_of_max_valuation_diff : finitary_prime_condition) (cs : coordinate_sublattice_2) (cg : prime_weight_condition_4) (cc : prime_norm_condition_1) (wf : AdmissibleHeightParameters) (wd : filtration_degree_additivity) (exists_diagonalizing_matrix : SeparatingCoordinateFamily) : field_arithmetic_condition_1 :=
  ⟨spe_100, h_loc_11365, finite_prime_condition_of_max_valuation_diff, cs, cg, cc cs cg, wf, wd, exists_diagonalizing_matrix⟩

end w_arith.E.ArithmeticHypotheses
