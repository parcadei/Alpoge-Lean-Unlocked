import P.ModelLiftingPrinciples_M74058
import P.MordellHeightConditionHolds_M98984

namespace w_arith.PolynomialLinearAlgebra_1

theorem explicit_mordell_estimate (s g n : ℕ) (pos : 0 < g) (le : g + n ≤ s) :
    pointed_mordell_bound g n s (1 / (s + 1)) (mordell_bound_1 23 s + 4 * s) :=
  valuation_operator_compatibility.LocalGermData.polynomial_and_valuation_bounds.1 g n s _ _ pos (mordell_height_condition_holds.2 s g n pos le).1

end w_arith.PolynomialLinearAlgebra_1
