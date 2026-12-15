module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.height_bound_of_extension
open AbcStatement_1 NumberField Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1

theorem one_le_comap_valuation_iff {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (x : K) :
    1 ≤ (O.comap f).valuation x ↔ 1 ≤ O.valuation (f x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have h1 : (O.comap f).valuation x ≠ 0 := by simpa using hx
  have h2 : O.valuation (f x) ≠ 0 := by simpa using hx
  rw [← inv_le_one₀ (zero_lt_iff.2 h1), ← inv_le_one₀ (zero_lt_iff.2 h2), ← map_inv₀, ← map_inv₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_inv₀]

theorem valuation_comparison_over_algebraic_closure {K α β : Type} [Field K] [CharZero K] (a : α → K) (b : β → K)
    (c : ℚ) (hc : c ≠ 0) (h : ∀ O : ValuationSubring K, rationals_and_tuple_mem_valuation_subring O a → ∃ j, 1 ≤ O.valuation (b j))
    (O : ValuationSubring (AlgebraicClosure K)) (h_arg_81 : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O)
    (ha : ∀ i, algebraMap K (AlgebraicClosure K) (a i * c) ∈ O) :
    ∃ j, 1 ≤ O.valuation (algebraMap K (AlgebraicClosure K) (b j)) := by
  have hO : rationals_and_tuple_mem_valuation_subring (O.comap (algebraMap K (AlgebraicClosure K))) a := by
    refine ⟨fun q => ?_, fun i => ?_⟩
    · rw [ValuationSubring.mem_comap, map_ratCast]
      exact h_arg_81 q
    · have hai : algebraMap K (AlgebraicClosure K) (a i) =
          algebraMap K (AlgebraicClosure K) (a i * c) * algebraMap K (AlgebraicClosure K) ((c⁻¹ : ℚ) : K) := by
        rw [← map_mul, mul_assoc, Rat.cast_inv, mul_inv_cancel₀ (Rat.cast_ne_zero.2 hc), mul_one]
      rw [ValuationSubring.mem_comap, hai]
      refine O.mul_mem _ _ (ha i) ?_
      rw [map_ratCast]
      exact h_arg_81 _
  obtain ⟨j, hj⟩ := h _ hO
  exact ⟨j, (one_le_comap_valuation_iff _ O (b j)).1 hj⟩

end w_arith.MonotoneChainCompleteness.height_bound_of_extension
