import P.Place_M18719

section

noncomputable section
namespace w_arith.arithmetic_scheme_condition_1
open Module Real NumberField Matrix AbcStatement_1
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace WeightedRingFiltration
variable (g : WeightedRingFiltration K n)
def height_1 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end WeightedRingFiltration

end w_arith.arithmetic_scheme_condition_1
