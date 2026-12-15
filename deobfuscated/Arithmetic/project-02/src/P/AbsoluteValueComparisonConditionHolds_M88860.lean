import P.PowMulMemOfSpanMulLe_M04593
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem absolute_value_comparison_condition_holds_2 : absolute_value_comparison_condition_7 := by
  intro cl L Ω _ _ _ t hB
  have := hB.char
  have := hB.alg
  have : CharZero L⟮t⟯ := algebraRat.charZero _
  obtain ⟨A, h1, h2⟩ := cl.integer_restriction L L⟮t⟯ (AdjoinSimple.gen L t)
    (fun h => hB.trans (by simpa using h.algebraMap (A := Ω)))
    (lift_injective _ (by rw [lift_adjoin_simple, IntermediateField.lift_top]; rfl)) 0 1
  obtain ⟨d, hd, -⟩ := cl.algebraic_field_condition_2 L⟮t⟯ Ω A
  refine ⟨d, by simpa [h2] using hd (AdjoinSimple.gen L t), fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply L L⟮t⟯ Ω, hd, h1]
  simp

end w_arith.ValuedFieldExtensions_5.Data_1
