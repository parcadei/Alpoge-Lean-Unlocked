import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_valuation_result : valuation_restriction_hypothesis := by
  intro hG hE L Ω F _ _ _ _ _ b hb z ι _ v i _ hl
  have g := hG L Ω F b hb (v i) z ((hl _).2 ⟨i, rfl⟩)
  exact hE L Ω F b hb Ω⟮z⟯ ι v _ g.1 fun w => (g.2.1 w).symm.trans (hl w)

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
