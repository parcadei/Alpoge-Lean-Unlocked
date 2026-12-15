module
public import P.DegreeMajorant_M53100

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Module

private theorem height_one_2 (K : Type) [Field K] [NumberField K] : ht (1 : K) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem finrank_intermediate_field_le {F : Type} [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : finrank ℚ K ≤ finrank ℚ F :=
  K.toSubalgebra.toSubmodule.finrank_le

private theorem adjoin_eq_top_of_image_generators {F : Type} [Field F] [CharZero F] (S : Set F)
    (T : Set (IntermediateField.adjoin ℚ S)) (hT : Subtype.val '' T = S) :
    IntermediateField.adjoin ℚ T = ⊤ := by
  apply IntermediateField.lift_injective (IntermediateField.adjoin ℚ S)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, hT]

theorem intermediate_field_condition_68 : intermediate_field_condition_1 := by
  intro C hC d n hn F _ _ hF x y hxy
  let K : IntermediateField ℚ F := IntermediateField.adjoin ℚ {(1 : F), 1, x, y}
  let x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ {(1 : K), 1, x', y'} = ⊤ :=
    adjoin_eq_top_of_image_generators _ _ (by simp [Set.image_insert_eq, x', y'])
  have hK : finrank ℚ K ≤ d := (finrank_intermediate_field_le K).trans hF
  have hn' : (C d : ℝ) * (1 + ht (1 : K) + ht (1 : K)) ≤ n := by
    rw [height_one_2, add_zero, add_zero, mul_one]
    exact_mod_cast hn
  have heq : (1 : K) * x' ^ n + 1 * y' ^ n = 1 := by
    apply Subtype.ext
    simpa [x', y'] using hxy
  rcases hC d K hK 1 1 x' y' hgen one_ne_zero one_ne_zero n hn' heq with h | h
  · left
    simpa [x', y'] using congrArg (fun z : K => (z : F)) h
  · have com_102 : Function.Injective (K.val : K →+* F).toMonoidHom := K.val.injective
    exact Or.inr ⟨com_102.isOfFinOrder_iff.mpr h.1, com_102.isOfFinOrder_iff.mpr h.2⟩

end Corollaries_1
