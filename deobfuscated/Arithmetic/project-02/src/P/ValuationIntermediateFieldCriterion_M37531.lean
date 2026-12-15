import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem valuation_intermediate_field_criterion_1 : valuation_extension_condition_178 := by
  intro hO k F _ _ _ _ Φ Ψ P f
  unfold Frame.exists_residue_specialization
  congr 1
  have h1 := hO k F Ψ.D Φ.D Ψ.x Ψ.hD
  have h2 := hO k F Φ.D Ψ.D Φ.x Φ.hD
  have ha : Φ.D P.exists_bounded_homogeneous_reduction = Φ.D Ψ.x * Ψ.D P.exists_bounded_homogeneous_reduction := by
    conv_lhs => rw [h1]
    rfl
  have hb : Ψ.D Φ.x * Φ.D Ψ.x = 1 := by
    have := Ψ.hD
    conv_lhs at this => rw [h2]
    exact this
  have eva_108 : Φ.D Ψ.x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hc : Ψ.D Φ.x = (Φ.D Ψ.x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [ha, hc]
  ring

end w_arith.IntermediateFieldIndependence_2
