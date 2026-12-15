import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem finite_span_norm_estimate : finite_family_basis_condition := by
  intro G hS hG hD hV hL h_loc_18705 L Ω F _ _ _ _ _ _ t hB X b S M hM
  have g := fun i => (hG L Ω F t hB X b).2 S _ hM.toCompatibleValuationReductions i
  refine ⟨hM.toCompatibleValuationReductions, fun i => (g i).2.1, fun i => (G.pow_dvd_of_mem_sup_span L Ω F t hB b _ _ (g i).1).2.1,
    fun β => (hV L Ω F t hB X b S M hM β).1, fun β => (hV L Ω F t hB X b S M hM β).2, hL L Ω F t hB X b S M hM,
    hM.slope, hM.par, hM.centre, ?_, hD L Ω F t hB X b S M hM⟩
  have h : ∑ i, S.d i = 2 * prime_matrix_condition_of_siegel_geometry Ω F - 2 := h_loc_18705 L Ω F t hB X b S M hM
  simp only [(hS L S).1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, S.value_sum_eq_sup_of_inj_on,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  unfold FiniteFieldFamily.n
  omega

end w_arith.IntermediateFieldIndependence_2.Local_1
