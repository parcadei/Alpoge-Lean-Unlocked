import P.PolynomialParameterBoundOfPowLe_M82316

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_place_comparison : valued_extension_assumption := by
  intro hG h_le_3895 int_109 hL L Ω F _ _ _ _ _ _ b S V hb hV f w hn hw hf
  have ch := h_le_3895 L Ω F b S V hb hV f hn.full
  rcases (int_109 L Ω F b S V hb hV f hn.full).2 w hw hf with ⟨i, rfl⟩ | ⟨β, hβ, h⟩
  · obtain ⟨P, hP, -⟩ := (ch.fibre 0).2 i
    exact ⟨⟨i, P⟩, hP, fun h => absurd ((hG L Ω F b hb _ f).2 (ch.pow_dvd_of_mem_sup_span i)).1 h.ne, fun a ha => ha.2.1⟩
  · refine ⟨β, hβ, fun h1 => by_contra fun h2 => ?_, fun a ha => ?_⟩
    · have := w.map_sub_lt h1 (h f ch.self)
      rw [sub_sub_cancel, hw, hb.const _ h2] at this
      exact lt_irrefl _ this
    · obtain ⟨s, hs, h1, h2⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
      have h3 := w.map_one_add_of_lt (h s hs)
      have h4 := (ch.val _ h2 w hw hf).1
      simp only [h1, algebraic_relation_of_cofinite_specializations, map_one, add_sub_cancel] at h3
      rwa [map_mul, h3, one_mul] at h4

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
