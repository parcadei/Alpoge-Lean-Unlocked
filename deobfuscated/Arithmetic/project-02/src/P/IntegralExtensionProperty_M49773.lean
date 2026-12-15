import P.TranslatedThresholdFamily_M97857
import P.ValuationHeightConditionHolds_M34191

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem integral_extension_property_3 : intermediate_field_integrality_condition_1 := by
  intro sp local_congruence_of_intertwining _ n F K _ _ _ _ _ _ C g n₀ n₁ N L X s b e hf hex
  have hx (γ : base_field ≃ₐ[F] base_field) : C.ρ γ X.x = X.x := by
    obtain ⟨j, l, l', -, -, h⟩ := hf.x
    simp [h, C.fix]
  have key (γ : base_field ≃ₐ[F] base_field) : (∀ i, ∃ j, γ (b i) = b j) ∧ ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.ρ γ (e w j) = e w j := by
    have hl := (sp.extend base_field K).2 (γ : base_field →+* base_field) (C.ρ γ) (C.map_aeval_eq_aeval_map_of_compatible γ)
    obtain ⟨σ, hσ⟩ := sp.exists_finsupp_finite_place_exponents _ _ base_field K base_field _ _ _ hl
    have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X.x = C.ρ γ X.x := .of_forall fun _ => (hx γ).symm
    refine ⟨fun i => ?_, fun w hw a => ?_⟩
    · obtain ⟨_, h⟩ := ((sp.intermediate_field_differential_condition _ _ base_field K base_field _ _ _ hl X (fun _ => X) σ hX hσ s b).2 hex).exists
      obtain ⟨m, h⟩ | ⟨y, h1, h2, h3⟩ := h i
      · have h' : γ (b i) = γ m := by rw [map_natCast]; exact h
        exact ⟨i, by rw [γ.injective h', map_natCast]⟩
      · obtain ⟨j, hj⟩ := hf.branch.exists_integral_tuple_nonvanishing y h1 h2
        exact ⟨j, (hj.trans h3).symm⟩
    · obtain ⟨h1, J, h2, h3⟩ := hf.basis w hw
      obtain ⟨_, h4⟩ := ((sp.filtered_piece_le_homogeneous_image _ _ base_field K base_field _ _ _ hl X (fun _ => X) σ hX hσ w).1 _ (Dua_100.pow_mul_mem_of_span_mul_le h1 a)).exists
      refine ((local_congruence_of_intertwining base_field K X s b hf.branch C.z w _ _ h1).2 J (fun j => (h2 j).2) (det_ne_zero_of_kronecker_delta h3)).2.2 _ h4 _
        (Dua_100.pow_mul_mem_of_span_mul_le h1 a) fun j => ?_
      obtain ⟨_, h5⟩ := ((sp.fiber_card_prod_le_card_fin _ _ base_field K base_field _ _ _ hl X (fun _ => X) σ hX hσ).2.1 C.z (J j) (e w a)).exists
      simp only [C.fix] at h5
      refine h5.trans ?_
      rw [h3]
      split_ifs <;> simp
  exact ⟨fun γ => (key γ).1, fun γ _ => hx γ, fun w hw j γ _ => (key γ).2 w hw j⟩

end w_arith.ValuedFieldExtensions_5.Data_1
