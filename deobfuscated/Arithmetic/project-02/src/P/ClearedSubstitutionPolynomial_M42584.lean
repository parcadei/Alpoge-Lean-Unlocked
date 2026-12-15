import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

theorem cleared_substitution_polynomial : valuation_separation_condition := by
  intro _ _ hU L Ω _ _ _ t hb N b
  obtain ⟨hpos, ⟨w, h_le_5601, hw⟩, -⟩ := hU L Ω t hb N b
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hw
    simp [eta_100] at hw
    linarith
  refine ⟨w, hw0, fun b' hb' hs => ?_⟩
  rw [hs w h_le_5601, hb'] at hw
  simp [eta_100] at hw
  linarith

end w_arith.IntermediateFieldIndependence_2
