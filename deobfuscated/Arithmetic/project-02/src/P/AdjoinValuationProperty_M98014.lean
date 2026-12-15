import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem adjoin_valuation_property : place_normalization_condition_2 := by
  intro hR hE hG hL L Ω F _ _ _ _ _ b hb z hz _
  obtain ⟨w₀, h₀⟩ := hR L Ω F b hb z hz
  obtain ⟨w, hw⟩ := hE Ω⟮z⟯ F w₀
  have h : IntegralValuationPresentation b w z := fun c =>
    ⟨(hw (algebraMap Ω _ c)).trans (h₀ c).1, (hw (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h₀ c).2⟩
  have g := hG L Ω F b hb w z h
  obtain ⟨n, v, wed_100, hl⟩ := hL L Ω F b hb Ω⟮z⟯ _ g.1
  exact ⟨n, v, wed_100, fun w' => (g.2.1 w').trans (hl w')⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
