import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

theorem valuation_extension_algebra_criterion : intermediate_field_valuation_condition_51 := by
  intro int_109 hM hA hC hR k F _ _ _ hK
  obtain ⟨x, hx, -⟩ := hK.group_scheme_of_fiber_conditions
  have hnc : ∀ c d : k, x - algebraMap k F c ≠ algebraMap k F d := by
    intro c d h
    apply hx
    rw [sub_eq_iff_eq_add] at h
    rw [h, ← map_add]
    exact isAlgebraic_algebraMap _
  choose f hf using fun c : k => int_109 k F (x - algebraMap k F c) (hnc c)
  haveI := hK.is_alg_closed
  have hinj : Function.Injective f := by
    intro c c' h
    have h1 := hf c
    have h2 := hf c'
    rw [h] at h1
    have g1 : (f c').finrank_le_sum_local_contributions 1 (x - algebraMap k F c) := Or.inr (by omega)
    have g2 : (f c').finrank_le_sum_local_contributions 1 (x - algebraMap k F c') := Or.inr (by omega)
    have lift_compatibility_of_intertwining := (f c').local_bound_sub hM hA g1 g2
    have e : x - algebraMap k F c - (x - algebraMap k F c') = algebraMap k F (c' - c) := by
      rw [map_sub]; ring
    rw [e] at lift_compatibility_of_intertwining
    exact (sub_eq_zero.mp ((f c').constant_eq_zero_of_vanishing hC lift_compatibility_of_intertwining)).symm
  exact Infinite.of_injective f hinj

end w_arith.IntermediateFieldIndependence_2
