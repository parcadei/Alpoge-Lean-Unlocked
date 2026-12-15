module
public import P.CurveOfInvariants_M50496

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open AbcStatement_1 Real Module NumberField

namespace log_norm_le_degree_height

noncomputable def affine_point_base_change (L : IntermediateField ℚ Algebraic_1) : L →+* ℂ :=
  ((algebraicClosure ℚ ℂ).val.comp L.val).toRingHom

theorem intermediate_field_embedding_apply (L : IntermediateField ℚ Algebraic_1) (x : L) :
    affine_point_base_change L x = ((x : Algebraic_1) : ℂ) := rfl

theorem log_plus_place_le_log_height {K : Type} [Field K] [NumberField K] (w : InfinitePlace K) (x : K) :
    log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, log⁺ (v x) := finsum_nonneg fun _ ↦ posLog_nonneg
  have hw : log⁺ (w x) ≤ (w.mult : ℝ) * log⁺ (w x) :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  have hsum : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
      (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

end log_norm_le_degree_height

open log_norm_le_degree_height in
theorem log_norm_le_degree_mul_height : log_norm_le_degree_height := by
  intro L _ x
  have hd : (finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have h_loc_19600 : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
    unfold ht
    field_simp
  rw [h_loc_19600, ← posLog_eq_log_max_one (norm_nonneg _), ← intermediate_field_embedding_apply,
    ← InfinitePlace.apply (affine_point_base_change L) x]
  exact log_plus_place_le_log_height _ x

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
