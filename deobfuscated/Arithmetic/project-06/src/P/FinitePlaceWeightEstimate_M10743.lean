module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_product_condition_2
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1

private theorem finsum_sum_type {α β : Type} (f : α ⊕ β → ℝ) (hf : f.support.Finite) :
    ∑ᶠ x, f x = ∑ᶠ a, f (.inl a) + ∑ᶠ b, f (.inr b) := by
  rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hf.inter_of_right _) (hf.inter_of_right _),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]

theorem finite_place_weight_estimate_1 (hPL : AbsoluteValueExtensionLaws) {F B ι : Type} [Field F] [NumberField F] [Finite B] [Finite ι]
    (j : B → F) (u : B → ι → F) (hj : ∀ β, j β ≠ 0) (hu : ∀ β i, u β i ≠ 0) (c : Place_1 F → B) (N : ℕ+)
    (ℓ : Place_1 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w, ℓ w ≤ Real.log (w.norm (j (c w))) - local_height_1 w (u (c w)) + Real.log (w.bound N)) :
    ∑ᶠ w, ℓ w ≤ adelic_height j u (fun v => c (.inl v)) (fun v => c (.inr v)) + 2 * finrank ℚ F * Real.log (N : ℕ) := by
  classical
  obtain ⟨-, -, hfin, hsum, -⟩ := hPL F
  let A : Place_1 F → ℝ := fun w => Real.log (w.norm (j (c w))) - local_height_1 w (u (c w))
  let has_normalized_inverse_data : Place_1 F → ℝ := fun w => Real.log (w.bound N)
  have h_finite_10 : A.support.Finite := by
    refine (Set.finite_iUnion fun β : B => (hfin _ (hj β)).1.union
      (Set.finite_iUnion fun i : ι => (hfin _ (hu β i)).1)).subset ?_
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨c w, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    exact hw (by simp [A, local_height_1, h1, h2])
  have hN : ((N : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have h_finite_41 : has_normalized_inverse_data.support.Finite := by
    refine (hfin _ hN).1.subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq]
    intro h1
    exact hw (by simp [has_normalized_inverse_data, Place_1.bound, h1])
  have hframe : ∑ᶠ w, A w = adelic_height j u (fun v => c (.inl v)) (fun v => c (.inr v)) := by
    rw [finsum_sum_type A h_finite_10, finsum_eq_sum_of_fintype]
    unfold adelic_height
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      have hc (x : ι → F) : local_height_1 (.inl v : Place_1 F) x = 0 := by
        unfold local_height_1
        split <;> rfl
      simp [A, hc, Place_1.norm, Real.log_pow]
  calc ∑ᶠ w, ℓ w ≤ ∑ᶠ w, (A w + has_normalized_inverse_data w) :=
        finsum_le_finsum hℓ ((h_finite_10.union h_finite_41).subset (Function.support_add A has_normalized_inverse_data)) fun w => h w
    _ = ∑ᶠ w, A w + ∑ᶠ w, has_normalized_inverse_data w := finsum_add_distrib h_finite_10 h_finite_41
    _ = _ := by rw [hframe, hsum N]

end w_arith.MonotoneChainCompleteness.valuation_product_condition_2
