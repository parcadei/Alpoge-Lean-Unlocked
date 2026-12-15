import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem intermediate_valuation_criterion : valuation_field_condition_21 := by
  intro int_109 hM hA hC hR k F _ _ _ _ a ha
  by_contra eva_108
  push_neg at eva_108
  have ha0 : a ≠ 0 := fun h => eva_108 0 (by simp [h])
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply eva_108 c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨P, hP⟩ := int_109 k F a⁻¹ hinv
  rw [P.valuation_exponent_inv_3 hM ha0] at hP
  have := (ha P).resolve_left ha0
  omega

end w_arith.IntermediateFieldIndependence_2
