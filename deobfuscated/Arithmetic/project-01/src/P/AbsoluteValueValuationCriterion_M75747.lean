module
public import P.DerivationFrameCondition_M45383

namespace w_arith.V.number_field_polynomial_2

public theorem absolute_value_valuation_criterion_1 : valuation_extension_condition_160 := by
  intro hS int_109 hP F _ _ 𝒢 a a' X L r ι γ β _ _ _ ξ y I v u h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_loc_5274 h12
  have hs : 𝒢.derivation_frame_condition a a' X L r ξ y I v u := ⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12⟩
  obtain ⟨N, τ, hb, hu, hl, h_exists_135⟩ := hS F 𝒢 a a' X L r ι γ β ξ y I v u hs
  refine ⟨N, τ, hb, hu, hl, fun w C => ?_⟩
  have hz := int_109 F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_exists_135 w C
  have hp := hP F 𝒢 a a' X L r N ι γ β ξ y I v u τ hs hb hu hl h_exists_135 w C
  exact ⟨hz.1, fun q hq hn hw hwq => ⟨hz.2 q hq hn hw hwq, hp q hq hn hw hwq⟩⟩

end w_arith.V.number_field_polynomial_2
