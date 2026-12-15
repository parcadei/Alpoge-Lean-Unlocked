module

public import P.PadicCoefficientBound_M63279
public import P.DistLeOfObservableFamilyClose_M80661
public import P.FinsetSumCharacterCongr_M81169
public import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem zmod_val_cast_roundtrip {m n : ℕ} [NeZero n] (h : m = n) (a : ZMod n) : (((a.val : ZMod m)).val : ZMod n) = a := by
  subst h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem update_right_exponents_inl (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (i : σ₁) (l : Fin N) :
    ExtendedRiemannHypothesis_1.complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inl i, l) = q (Sum.inl i) := by
  simp [ExtendedRiemannHypothesis_1.complex_region, sum_index_finset]

omit [DecidableEq σ₁] [DecidableEq σ₀] in
theorem inl_not_mem_sum_index (i : σ₁) : (Sum.inl i : σ₁ ⊕ σ₀) ∉ sum_index_finset σ₁ σ₀ := by
  simp [sum_index_finset]

def left_index_compl_equiv (N : ℕ) : σ₁ × Fin N ≃ {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ sum_index_finset σ₁ σ₀} :=
  Equiv.ofBijective (fun k => ⟨(Sum.inl k.1, k.2), inl_not_mem_sum_index k.1⟩)
    ⟨fun a b h => by
      have h' := congrArg Subtype.val h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h'
      exact Prod.ext h'.1 h'.2,
    fun k => by
      obtain ⟨⟨a, l⟩, h⟩ := k
      cases a with
      | inl i => exact ⟨(i, l), rfl⟩
      | inr j => exact absurd h (by simp [sum_index_finset])⟩

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.ModularFiberCounts
