module
public import P.MvPolynomialLiftingCondition_M21334
public import P.PolynomialSystemVanishingCondition_M40234

@[expose] public section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

theorem degree_complexity_of_polynomial_condition (hA : polynomial_lattice_condition) (hC : polynomial_generator_condition_2)
    (h_arg_8497 : ∀ q l : ℕ, polynomial_degree_parameters 2 q (polynomial_size_bound_8 q) (pow_four_half_size_sub_one q l) l)
    (h_arg_9786 : ∀ m N : ℕ, 2 * m + 3 ≤ N → binary_homogeneous_threshold_witness m N ((N + 1) ^ (4 * m + 2))) (q : ℕ) :
    prime_sequence_growth q (polynomial_size_bound_add_three q) (pow_four_half_size_sub_one q) (polynomial_complexity_bound_9 q) := fun l =>
  hC q (polynomial_size_bound_8 q + 2) (pow_four_half_size_sub_one q l) l (polynomial_complexity_bound_9 q l) (hA q (polynomial_size_bound_8 q) (pow_four_half_size_sub_one q l) l (h_arg_8497 q l))
    (h_arg_9786 _ _ (by nlinarith [Nat.zero_le ((pow_four_half_size_sub_one q l + 1) ^ 2 * (l + polynomial_size_bound_8 q))]))

end w_arith.ridout_form_condition.ValuationOperatorBounds
