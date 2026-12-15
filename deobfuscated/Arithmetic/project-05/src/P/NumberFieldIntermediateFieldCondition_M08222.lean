module
public import P.DegreeMajorant_M53100

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Module

private lemma finite_dimensional_and_finrank_le (F : Type) [Field F] [NumberField F]
    (K : IntermediateField ℚ F) : FiniteDimensional ℚ K ∧ finrank ℚ K ≤ finrank ℚ F :=
  ⟨inferInstance, LinearMap.finrank_le_finrank_of_injective
    (f := (IntermediateField.val K).toLinearMap) Subtype.val_injective⟩

private lemma is_of_fin_order_coe {F : Type} [Field F] [NumberField F]
    {K : IntermediateField ℚ F} {z : K} (hz : IsOfFinOrder z) : IsOfFinOrder (z : F) := by
  rw [isOfFinOrder_iff_pow_eq_one] at hz ⊢
  obtain ⟨m, hm, h_le_1494⟩ := hz
  exact ⟨m, hm, by rw [← IntermediateField.coe_pow, h_le_1494, IntermediateField.coe_one]⟩

theorem number_field_intermediate_field_condition_2 : number_field_tower_condition_4 := by
  intro C hH hC d F _ _ hF a b x y ha hb n hn heq
  set K := IntermediateField.adjoin ℚ ({a, b, x, y} : Set F)
  obtain ⟨hfin, hle⟩ := finite_dimensional_and_finrank_le F K
  have : NumberField K := ⟨⟩
  set a' : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set b' : K := ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set x' : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  set y' : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  have hgen : IntermediateField.adjoin ℚ ({a', b', x', y'} : Set K) = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    simp only [Set.image_insert_eq, Set.image_singleton, a', b', x', y', K]
  have global_bound_of_local_estimates : ht a' = ht a := (hH K F a').symm
  have denominator_mul_height_le_prod : ht b' = ht b := (hH K F b').symm
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  have hb' : b' ≠ 0 := fun h => hb (congrArg Subtype.val h)
  have heq' : a' * x' ^ n + b' * y' ^ n = 1 := Subtype.ext (by simpa [a', b', x', y'] using heq)
  rcases hC d K (hle.trans hF) a' b' x' y' hgen ha' hb' n (by rwa [global_bound_of_local_estimates, denominator_mul_height_le_prod]) heq' with
    h | ⟨hx, hy⟩
  · left
    simpa [a', b', x', y'] using congrArg Subtype.val h
  · exact Or.inr ⟨is_of_fin_order_coe hx, is_of_fin_order_coe hy⟩

end Corollaries_1
