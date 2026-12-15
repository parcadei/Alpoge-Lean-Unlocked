module
public import P.PlaneModel_M52733

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open IntermediateField

namespace continuous_subfield_condition_1
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem fg_top_of_finite_extension (t : K) [FiniteDimensional F⟮t⟯ K] :
    (⊤ : IntermediateField F K).FG := by
  have : Algebra.EssFiniteType F F⟮t⟯ :=
    IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.comp F F⟮t⟯ K
  exact fg_top F K

theorem trdeg_eq_one_of_finite_over_simple (t : K) (ht : Transcendental F t) [FiniteDimensional F⟮t⟯ K] :
    Algebra.trdeg F K = 1 := by
  have hb : IsTranscendenceBasis F ![t] := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_iff_transcendental.mpr ht, ?_⟩
    have hr : Set.range ![t] = {t} := by simp
    rw [hr, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

end continuous_subfield_condition_1

open continuous_subfield_condition_1 in
theorem intermediate_field_integer_property : continuous_subfield_condition_1 := by
  intro F K _ _ _ h
  obtain ⟨⟨t, ht, hfin⟩, hclosed⟩ := h
  exact ⟨fg_top_of_finite_extension t, trdeg_eq_one_of_finite_over_simple t ht, fun x hx => hclosed x hx⟩

end w_arith.tower_pairing_criterion
