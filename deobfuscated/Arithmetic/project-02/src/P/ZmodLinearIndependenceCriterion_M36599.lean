import P.PeriodPairSmul_M49963
import P.SeparatingFormFamily_M76739

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem zmod_linear_independence_criterion : residue_ring_linear_independence_condition := by
  intro ρ
  refine ⟨⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)ᵒᵈ), fun i j => ?_⟩,
    ⟨(MonomialOrder.lex : MonomialOrder (Fin ρ)), fun i j => ?_⟩⟩
  · exact (Finsupp.Lex.single_lt_iff (α := (Fin ρ)ᵒᵈ)
      (a := OrderDual.toDual j) (b := OrderDual.toDual i)).trans OrderDual.toDual_lt_toDual
  · change toLex (Finsupp.single i 1) < toLex (Finsupp.single j 1) ↔ j < i
    exact Finsupp.Lex.single_lt_iff

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
