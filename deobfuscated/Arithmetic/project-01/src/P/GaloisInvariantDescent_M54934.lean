import P.NatCastNeZeroAndValuationOne_M07425
import P.DerivationMulDivMul_M85220

open Module

namespace w_arith.dyadic_derivation_condition.DyadicValuations

variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem galois_invariant_descent (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) (n : ℕ) :
    ∀ (K : Type) [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E], finrank K E = n →
      (∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O) →
        ∀ y : E, derivation_eval_quotient k y ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ _ _ _ hn hσ y
  by_cases hfix : ∀ (τ : E ≃ₐ[K] E) β, τ β = β
  · obtain ⟨a, rfl⟩ : y ∈ Set.range (algebraMap K E) :=
      IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed y).mpr fun τ => hfix τ y)
    exact Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩
  push Not at hfix
  obtain ⟨τ, β, hτ⟩ := hfix
  obtain ⟨γ, hγ, ⟨σ₀, h_ne_zero_819⟩, hsep⟩ := exists_conjugate_of_nonfixed_element (k := k) O hk hσ hτ
  have hbot : IntermediateField.adjoin K {γ} ≠ ⊥ := by
    rw [Ne, IntermediateField.adjoin_simple_eq_bot_iff, IntermediateField.mem_bot]
    rintro ⟨a, rfl⟩
    exact h_ne_zero_819 (σ₀.commutes a)
  have hlt : finrank (IntermediateField.adjoin K {γ}) E < n := by
    have h1 : finrank K (IntermediateField.adjoin K {γ}) ≠ 1 :=
      fun h => hbot (IntermediateField.finrank_eq_one_iff.mp h)
    have h0 : 0 < finrank K (IntermediateField.adjoin K {γ}) := Module.finrank_pos
    have h2 : 0 < finrank (IntermediateField.adjoin K {γ}) E := Module.finrank_pos
    rw [← hn, ← Module.finrank_mul_finrank K (IntermediateField.adjoin K {γ}) E]
    nlinarith [Nat.lt_of_le_of_ne h0 (Ne.symm h1)]
  have hσ' : ∀ (σ : E ≃ₐ[IntermediateField.adjoin K {γ}] E) x, σ x ∈ O ↔ x ∈ O :=
    fun σ x => hσ (σ.restrictScalars K) x
  refine Submodule.span_le.mpr ?_ (ih _ hlt (IntermediateField.adjoin K {γ}) rfl hσ' y)
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact galois_difference_valuation_estimate O hσ hγ hsep z.2

end w_arith.dyadic_derivation_condition.DyadicValuations

namespace w_arith.dyadic_derivation_condition

theorem valuation_field_transfer : bombieri_lang_condition_2 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk hσ y
  exact DyadicValuations.galois_invariant_descent O hk _ K rfl hσ y

end w_arith.dyadic_derivation_condition
