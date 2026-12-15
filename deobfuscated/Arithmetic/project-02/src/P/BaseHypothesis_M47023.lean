import P.FiniteBoundIffShifted_M28006

namespace w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair

def base_hypothesis_1 : Prop := ∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ genus_rank_bound (2 * n + 1 - n.gcd 4) 1 a b B

def not_genus_rank_bound_of_lt_one_1 : Prop := ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ genus_rank_bound g r a b B

end w_arith.PolynomialLinearAlgebra_1.is_local_equation_pair
