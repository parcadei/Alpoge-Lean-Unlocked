import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem finsupp_valuation_condition_1 : valuation_integrality_condition_18 := by
  intro hI hM hA hC _ k F _ _ _ _ A B s t u v hs ht hs0 exc_101 h_arg_728 hu wed_100 hsum
  have hv' : v = -(s * u) / t := by
    field_simp
    linear_combination hsum
  refine ⟨u / t, ?_, by field_simp, ?_⟩
  · rw [hI k F] at hu wed_100 ⊢
    intro P
    by_cases hu0 : u = 0
    · left; simp [hu0]
    have hw0 : u / t ≠ 0 := div_ne_zero hu0 exc_101
    right
    have hsub : (B - A) P = B P - A P := Finsupp.sub_apply B A P
    rw [hsub]
    rcases h_arg_728 P with h | h
    · have height_cons_one_le_sum : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsum
        exact hu0 ((mul_eq_zero.mp hsum).resolve_left hs0)
      have hw : u / t = -v / s := by
        rw [hv']; field_simp
      rw [hw, P.ord_div hM (neg_ne_zero.mpr height_cons_one_le_sum) hs0, P.valuation_neg hM]
      have := (wed_100 P).resolve_left height_cons_one_le_sum
      omega
    · rw [P.ord_div hM hu0 exc_101]
      have := (hu P).resolve_left hu0
      omega
  · rw [hv']; field_simp

end w_arith.IntermediateFieldIndependence_2
