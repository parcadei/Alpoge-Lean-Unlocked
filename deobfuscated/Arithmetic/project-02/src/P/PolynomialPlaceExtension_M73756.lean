import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_place_extension : valued_extension_statement := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.infinite_of_trivial_reduction
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.filtration_data_of_injective_cast.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
