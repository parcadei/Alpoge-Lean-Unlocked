import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M53115

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

theorem polynomial_valuation_property_7 : valuation_tower_condition_15 := by
  intro h_loc_22160 hPL hSP n X O
  obtain ⟨⟨s, hs⟩, hP⟩ := h_loc_22160 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, -⟩ := hP s hs
  let C : residue_model_polynomial_vector_condition.CharZeroCoordinateData d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hC : C.τ = X.τ := hyT
  obtain ⟨hq, hl⟩ := hPL d C O
  rw [hC] at hq hl
  exact ⟨hq, hl, fun π hπ height_ratio_le hlt => hSP d C O π height_ratio_le hπ hlt⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
