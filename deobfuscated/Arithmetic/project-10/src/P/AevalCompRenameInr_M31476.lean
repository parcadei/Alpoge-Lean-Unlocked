module
public import P.Specialises_M41266

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial

namespace LocalFieldExtension_1
variable {γ ι S : Type} [CommRing S] (c : γ → ℤ)

theorem aeval_comp_rename_inr (x : ι → S) : (normalized_residue_map Empty.elim x).comp (specialise_1 c) = normalized_residue_map c x :=
  ringHom_ext (fun r => by simp) fun l => by
    rw [RingHom.comp_apply, specialise_1, normalized_residue_map, normalized_residue_map, eval₂Hom_X', eval₂Hom_X']
    rcases l with g | i
    · exact eval₂Hom_C _ _ _
    · exact eval₂Hom_X' _ _ _

theorem normalized_residue_specialise (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) : normalized_residue_map Empty.elim x (specialise_1 c F) = normalized_residue_map c x F :=
  DFunLike.congr_fun (aeval_comp_rename_inr c x) F

theorem specialize_residue_weighted_subobject (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    residue_weighted_subobject Empty.elim x Θ (a.map (specialise_1 c)) = residue_weighted_subobject c x Θ a := by
  rw [residue_weighted_subobject, Polynomial.eval₂_map, aeval_comp_rename_inr, residue_weighted_subobject]

theorem pderiv_aeval_constants (o : ι) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv (.inr o) (specialise_1 c F) = specialise_1 c (pderiv (.inr o) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => rw [specialise_1, eval₂Hom_C, pderiv_C, pderiv_C, map_zero]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F l hF =>
    have : pderiv (.inr o) (specialise_1 c (X l)) = specialise_1 c (pderiv (.inr o) (X l)) := by
      rw [specialise_1, eval₂Hom_X']
      rcases l with g | i
      · rw [Sum.elim_inl, pderiv_C, pderiv_X_of_ne Sum.inl_ne_inr, map_zero]
      · rcases eq_or_ne i o with rfl | h
        · rw [Sum.elim_inr, pderiv_X_self, pderiv_X_self, map_one]
        · rw [Sum.elim_inr, pderiv_X_of_ne (Sum.inr_injective.ne h), pderiv_X_of_ne (Sum.inr_injective.ne h), map_zero]
    simp only [map_mul, map_add, pderiv_mul, hF, this]

end LocalFieldExtension_1
open LocalFieldExtension_1

theorem number_field_algebra_condition_1 : projective_specialization_trace_and_eval := by
  rintro γ Φ B s 𝓖 c 𝓜 ⟨⟨h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582⟩, hdl, hW, h_le_2620, hP⟩
  refine ⟨fun h S _ T Θ v hu hw wed_100 => ?_, fun S _ t => ?_, fun L _ _ t ϑ => funext fun f => ?_⟩
  · have arg : ∀ β, 𝓜.arg v β = 𝓖.arg v β := fun β => by
      unfold ProjectiveImageCriterion.arg
      rw [h2, h4, h5]
    have := h S T Θ v (by rwa [← hdl, normalized_residue_specialise]) (by rwa [← hW, specialize_residue_weighted_subobject])
      fun f => by rw [← hdl, normalized_residue_specialise, ← (h_le_2620 f).1, specialize_residue_weighted_subobject, wed_100]
    simpa only [← hW, Polynomial.derivative_map, specialize_residue_weighted_subobject, ← fun f => (h_le_2620 f).1, ← fun f => (h_le_2620 f).2, ← hP,
      pderiv_aeval_constants, normalized_residue_specialise, arg, ← h1, ← h2, ← h3, ← h4, ← h5, ← abv_100, ← h7, ← h_loc_9582] using this
  · exact ⟨by rw [← hdl, normalized_residue_specialise], by rw [← hW, Polynomial.map_map, aeval_comp_rename_inr],
      fun f => by rw [← (h_le_2620 f).2, Polynomial.map_map, aeval_comp_rename_inr]⟩
  · rw [ProjectiveImageCriterion.val, ProjectiveImageCriterion.val, ← hdl, normalized_residue_specialise, ← (h_le_2620 f).1, specialize_residue_weighted_subobject]

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
