import P.ExistsInvariantLeftIdentity_M08086

noncomputable section

namespace w_arith.EffectiveForm_1.FiniteNaturalSets

variable {α : Type} [Pol_100 α]

theorem linear_differential_operator_identity {f : α × ℕ → ℕ} {n : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hn : SublatticeShiftAndTailConditions n) :
    SublatticeShiftAndTailConditions fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have span_pow_le_derivation_filtration := SublatticeShiftAndTailConditions.bounded_sum_of_computable c
  refine SublatticeShiftAndTailConditions.hei_100 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem logarithmic_size_estimate {f : α × ℕ → ℝ} {n : α → ℕ} (hf : SublatticeShiftAndTailConditions f) (hn : SublatticeShiftAndTailConditions n) :
    SublatticeShiftAndTailConditions fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (linear_differential_operator_identity hf.size hn).derivation_valuation_bound_mono.bounded_absolute_sum_of_le fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => abs_le_size _)

end w_arith.EffectiveForm_1.FiniteNaturalSets
