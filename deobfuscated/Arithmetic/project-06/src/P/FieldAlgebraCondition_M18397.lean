import P.EvaluationLogHeightSum_M91223

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
theorem field_algebra_condition_5 : germ_derivation_bound_of_embedding := by
  intro h_loc_1609 F₀ F _ _ _ _ 𝒢 𝒢' ε X L hsurj hX
  have h_loc_18598 : 𝒢'.IndependentTriple X L 𝒢'.D := ((h_loc_1609 F 𝒢' 0 X L).2.1 hX).1
  have hinj : Function.Injective (Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e) := by
    rintro (a | a) (b | b) h
    · exact a.elim0
    · exact a.elim0
    · exact b.elim0
    · exact congrArg Sum.inr (ε.e.injective h)
  have h_loc_24996 : (Sum.elim (Fin.elim0 : Fin 0 → Derivation ℚ 𝒢'.K 𝒢'.K) (𝒢'.D ∘ ε.e)) =
      𝒢'.D ∘ Sum.elim (Fin.elim0 : Fin 0 → Fin 𝒢'.s) ε.e := by
    funext a
    rcases a with a | a
    · exact a.elim0
    · rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [h_loc_24996]
    exact h_loc_18598.1.comp _ hinj
  · rintro (a | a) i
    · exact a.elim0
    · exact h_loc_18598.2 (ε.e a) i
  · have h := Fintype.card_of_bijective (⟨ε.e.injective, hsurj⟩ : Function.Bijective ε.e)
    simpa using h

end w_arith.V.number_field_polynomial_2.ExponentialHeightBounds.LogarithmicGrowth
