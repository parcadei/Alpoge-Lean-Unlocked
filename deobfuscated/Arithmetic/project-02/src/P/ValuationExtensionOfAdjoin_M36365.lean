import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_extension_of_adjoin : valuation_subfield_condition_4 := by
  intro hP hG hE L Ω F _ _ _ _ _ b hb w z h
  have g := hG L Ω F b hb w z h
  have h1 : edge_embedding_compatible b (w.comap (algebraMap Ω⟮z⟯ F)) := ⟨fun c => (h c).1, fun r => by
    obtain ⟨p, q, -, hr⟩ := g.2.2 Unit fun _ => r
    obtain ⟨k, hk⟩ := (hP L Ω b hb).exists_strip_exp_power (p ())
    exact ⟨_, (hr ()).1.trans hk⟩⟩
  refine ⟨h1, fun w' => ⟨fun h' r => ?_, fun h' c => ⟨?_, ?_⟩⟩, fun _ => hE L Ω F b hb Ω⟮z⟯ _ w h1 fun _ => rfl⟩
  · obtain ⟨p, q, hq, hr⟩ := g.2.2 Unit fun _ => r
    have g' := (hG L Ω F b hb w' z h').1
    have := congrArg w' (hr ()).2
    rwa [map_mul, g', g', hq, mul_one, ← (hr ()).1] at this
  · exact (h' (algebraMap Ω _ c)).trans (h c).1
  · exact (h' (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h c).2

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
