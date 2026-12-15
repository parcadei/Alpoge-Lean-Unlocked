import P.ExistsCommonHomogeneousDenominator_M02339
import P.Bounded_M51105

namespace w_arith.PolynomialLinearAlgebra_1

def computable_growth_function : ℕ → ℕ := V.EffectiveForm_1.jump_1^[24] fun b => ack (4 * b + 21) (b + 5)

def computable_growth_with_valuation_bounds : Prop :=
  Computable computable_growth_function ∧ ∀ g d : ℕ, d ≤ g → global_valuation_condition_5 d g (1 / (g + 1)) (computable_growth_function g)

end w_arith.PolynomialLinearAlgebra_1
