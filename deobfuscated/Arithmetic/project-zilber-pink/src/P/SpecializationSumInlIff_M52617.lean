import P.ParameterFamilyControl_M62577

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open Fintype (card)

namespace solution_height_bound

theorem exceptional_of_algebra_map {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω] {e : ℕ} {t : ι → F}
    (h : Exceptional_1 e (algebraMap F Ω ∘ t)) : Exceptional_1 e t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, (algebraMap F Ω).injective ?_⟩
  rw [map_zero, ← aeval_algebraMap_apply]
  exact hz

theorem specialization_sum_inl_iff {γ β ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ ⊕ β → Ω) :
    IntegralPolynomialCoordinates.mv_polynomial_family_specialization (fun i => rename (Sum.map Sum.inl id) (Y i)) c ↔ IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (c ∘ Sum.inl) := by
  unfold IntegralPolynomialCoordinates.mv_polynomial_family_specialization
  simp only [aeval_rename, Sum.elim_comp_map, Function.comp_id]

end solution_height_bound

open solution_height_bound in
theorem solution_height_estimate : solution_height_bound := by
  intro hT a G G' exists_square_parameter_configuration h_loc_8218 h_le_3214 F γ σ ι κ _ _ _ _ _ _ _ s r g e 𝒮 ρ c ϑ x Y ha h_loc_18029 com_102 hreg h_loc_18213 hι h_le_854 hW
  have hG : ∀ b, b + 2 ≤ G b := w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.add_two_le_majorant_1 exists_square_parameter_configuration.1
  have h2 : G (G g) ≤ G (G (G g)) := (Nat.le_add_right _ 2).trans (hG _)
  obtain ⟨κ', _, V', h_arg_2048, hV'⟩ := h_le_3214 γ σ s r (G g) 𝒮 ρ e ha h_loc_18029
  have h_le_3720 : card (γ ⊕ Bool) ≤ G (G (G g)) := by
    have := h_loc_18029.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ κ' (G (G (G g))) (G (G (G g))) V'
    (fun i => rename (Sum.map Sum.inl id) (Y i)) h_le_3720 hι
    (fun i => bombieri_lang_height_conjecture_1.effective_form_bound_mono h2 (h_arg_2048 i))
    (fun i => bombieri_lang_height_conjecture_1.bounded_rename_of_le (h_le_854 i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, h_loc_13664, co_mul_vec_eq_map_of_real_mul_vec⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, h_loc_18741, hw⟩ := h_loc_8218 γ σ Ω s r (G g) 𝒮 ρ e (c' ∘ Sum.inl) (t' ∘ e) (c' (.inr true))
        ha h_loc_18029 hvalid h_loc_13664 (by rw [co_mul_vec_eq_map_of_real_mul_vec]; exact hind)
      exact (specialization_sum_inl_iff Y c').2 (hW Ω (c' ∘ Sum.inl) z q t₀ h_loc_18741 hw))
  obtain ⟨y₀, hy₀⟩ := (hV' F (x ∘ Sum.inl) c ϑ).2 ⟨com_102, hreg, by
    show 𝒮.exists_geometric_bound_of_generators c (fun i => x (.inl (e i))) ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [h_loc_18213]⟩
  suffices h : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra F Ω],
      Exceptional_1 (2 ^ G' g) (x ∘ Sum.inl) ∨ IntegralPolynomialCoordinates.mv_polynomial_family_specialization Y (algebraMap F Ω ∘ c) from
    h (AlgebraicClosure F)
  intro Ω _ _ _ _
  have house_zero_2 : ∀ i, aeval (Sum.elim (algebraMap F Ω ∘ (x ∘ Sum.inl))
      (algebraMap F Ω ∘ Sum.elim c fun b => cond b ϑ y₀)) (V' i) = 0 := by
    intro i
    rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]
  rcases hT' Ω _ _ house_zero_2 with h_loc_16384 | hme_100
  · have hF := exceptional_of_algebra_map h_loc_16384
    have hle := w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.iterated_coordinate_bound exists_square_parameter_configuration g
    exact Or.inl (w_arith.Variants_1.PrimeFamilyCompatibility.RelatedMatrixImages.is_arithmetic_degree_bound.exceptional_mono_1 hle hF)
  · have hY := (specialization_sum_inl_iff Y _).1 hme_100
    rw [Function.comp_assoc, Sum.elim_comp_inl] at hY
    exact Or.inr hY

end w_arith.Variants_1.FieldPointFunctor.number_field_integrality_condition_34
