import P.AtlasReductionPrinciple_M28501

set_option autoImplicit false

open MvPolynomial IntermediateField

namespace ProjectiveVarieties_1.D

theorem number_field_finset_of_intermediate_field : w_arith.dyadic_derivation_condition.valuation_height_condition_1 → finite_enlargement_eval_height_bound := by
  intro padic_series_coeff E _ _ p τ T hT
  classical
  have lo : ∀ y ∈ adjoin ℚ (Set.range τ), wit_100 τ y := fun y k => isAlgebraic_algebraMap (⟨y, k⟩ : adjoin ℚ (Set.range τ))
  have l1 : ∀ z ∈ T ∪ Finset.univ.image τ, wit_100 τ z := fun z k => (Finset.mem_union.1 k).elim (hT z) fun k => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 k
    exact lo _ (subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨h, C, -, hb⟩ := padic_series_coeff E (Fin p) τ _ l1
  have h_mem_2458 : ∀ a, τ a ∈ insert (aeval τ h)⁻¹ (T ∪ Finset.univ.image τ) := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
  refine ⟨insert (aeval τ h)⁻¹ (T ∪ Finset.univ.image τ), max C 0,
    Finset.subset_union_left.trans (Finset.subset_insert _ _), h_mem_2458, fun z k => (Finset.mem_insert.1 k).elim (fun e => ?_) (l1 z),
    le_max_right _ _, fun F _ _ B ev sub ⟨φ, e⟩ z k => ?_⟩
  · rw [e, ← aeval_map_algebraMap ℚ τ h]
    refine lo _ (inv_mem (algebra_adjoin_le_adjoin ℚ _ ?_))
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · have v : ∀ y ∈ B, (⟨B.toSubring, φ⟩ : w_arith.V.FieldValuedPoint E F).val y = ev y := fun y m => (dif_pos m).trans (e ⟨y, m⟩).symm
    have := hb F ⟨B.toSubring, φ⟩ (fun a => sub (h_mem_2458 a)) (sub (Finset.mem_insert_self _ _)) z (by
      rwa [← Finset.coe_insert, Finset.mem_coe]) (sub k)
    simp only [v _ (sub k), fun a => v _ (sub (h_mem_2458 a))] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)))

end ProjectiveVarieties_1.D
