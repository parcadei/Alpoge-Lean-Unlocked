import P.BlockIndex_M33352

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm

def idempotent_equation (r : ℕ) : MvPolynomial (IntegralLieBracketBasis r) ℤ :=
  exists_uniform_valuation_bound_of_is_algebraic r 0 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 1) + X IntegralLieBracketBasis.loc_100 ^ r * exists_uniform_valuation_bound_of_is_algebraic r 1 * X (IntegralLieBracketBasis.q 2))
def idempotent_polynomial (r : ℕ) : MvPolynomial (IntegralLieBracketBasis r) ℤ :=
  exists_uniform_valuation_bound_of_is_algebraic r 1 * (exists_uniform_valuation_bound_of_is_algebraic r 2 * X (IntegralLieBracketBasis.q 0) - X IntegralLieBracketBasis.exists_bounded_projective_scaling ^ r * exists_uniform_valuation_bound_of_is_algebraic r 0 * X (IntegralLieBracketBasis.q 2))

end w_arith.A
