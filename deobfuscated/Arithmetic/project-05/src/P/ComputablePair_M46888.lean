module
public import P.PowFourHalfSizeSubOne_M84298

@[expose] public section

namespace w_arith.ridout_form_condition.ValuationOperatorBounds

def polynomial_size_growth_pow_bounds : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ add_four q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((add_four q + 1) * 2) ≤ 2 ^ polynomial_degree_growth_bound_1 q

def computable_pair : Prop := ∀ q : ℕ, Computable (pow_four_half_size_sub_one q) ∧ Computable (polynomial_complexity_bound_9 q)

end w_arith.ridout_form_condition.ValuationOperatorBounds
