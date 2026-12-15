import P.QuotientMemOfValuationLt_M99617
import P.ExistsPrimeKernelFactor_M61751
import P.ExistsPowerValuationEq_M63265

open KaehlerDifferential

namespace w_arith.dyadic_derivation_condition.ValuationFamily_1

variable {k K E : Type} [Field k] [CharZero k] [Field K] [Field E] [Algebra k E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E] {O : ValuationSubring E}

theorem quotient_mem_of_conjugates_le (hk : ∀ a : k, algebraMap k E a ∈ O) {w : E} (hw : O.valuation w = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w)
    (hconj : ∀ σ : E ≃ₐ[K] E, O.valuation (σ w) ≤ 1) :
    derivation_eval_quotient k w ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  obtain ⟨θ, hθ, h_arg_8215, h_loc_1755⟩ := exists_prime_kernel_factor (k := k) (K := K) O hk
  have h_ne_zero_1249 : θ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hθ]; exact one_ne_zero)
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h1 : derivation_eval_quotient k θ ∈ dis_101 k O (Set.range (algebraMap K E)) := quotient_mem_of_valuation_lt O hθ fun σ => by
    by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
    · exact Or.inl (h_arg_8215 σ hσ)
    · exact Or.inr (h_loc_1755 σ hσ)
  have h2 : derivation_eval_quotient k (θ * w) ∈ dis_101 k O (Set.range (algebraMap K E)) :=
    quotient_mem_of_valuation_lt O (by rw [map_mul, hθ, hw, one_mul]) fun σ => by
      by_cases hσ : ∀ x, σ x ∈ O ↔ x ∈ O
      · exact Or.inl (by rw [map_mul, h_arg_8215 σ hσ, hfix σ hσ])
      · refine Or.inr ?_
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le (h_loc_1755 σ hσ) (hconj σ)
  have e : derivation_eval_quotient k w = derivation_eval_quotient k (θ * w) - derivation_eval_quotient k θ := by rw [derivation_mul_div_mul h_ne_zero_1249 hw0]; abel
  rw [e]
  exact sub_mem h2 h1

theorem derivation_quotient_mem (hk : ∀ a : k, algebraMap k E a ∈ O) {y : E} (hy : O.valuation y = 1)
    (hfix : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ y = y) :
    derivation_eval_quotient k y ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  classical
  obtain ⟨c, hc⟩ := exists_subset_shift_of_norm_le (k := k) O hk (Finset.univ.image fun σ : E ≃ₐ[K] E => σ y)
  have h_loc_986 := fun σ : E ≃ₐ[K] E => hc (σ y) (Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  have h_ne_zero_788 : ∀ σ : E ≃ₐ[K] E, σ (y - c)⁻¹ = (σ y - c)⁻¹ := fun σ => by
    rw [map_inv₀, map_sub, map_natCast]
  have hyc : O.valuation (y - c) = 1 := (hc y (Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩)).1 hy.le
  have hs : O.valuation (y - c)⁻¹ = 1 := by rw [map_inv₀, hyc, inv_one]
  have hy0 : y ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hy]; exact one_ne_zero)
  have hs0 : (y - c)⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hs]; exact one_ne_zero)
  have h1 : derivation_eval_quotient k (y - c)⁻¹ ∈ dis_101 k O (Set.range (algebraMap K E)) :=
    quotient_mem_of_conjugates_le hk hs (fun σ hσ => by rw [h_ne_zero_788, hfix σ hσ]) fun σ => by
      rw [h_ne_zero_788]
      exact (h_loc_986 σ).2.1
  have h2 : derivation_eval_quotient k ((y - c)⁻¹ * y) ∈ dis_101 k O (Set.range (algebraMap K E)) :=
    quotient_mem_of_conjugates_le hk (by rw [map_mul, hs, hy, one_mul])
      (fun σ hσ => by rw [map_mul, h_ne_zero_788, hfix σ hσ]) fun σ => by
      rw [map_mul, h_ne_zero_788, mul_comm]
      exact (h_loc_986 σ).2.2.1
  have e : derivation_eval_quotient k y = derivation_eval_quotient k ((y - c)⁻¹ * y) - derivation_eval_quotient k (y - c)⁻¹ := by rw [derivation_mul_div_mul hs0 hy0]; abel
  rw [e]
  exact sub_mem h2 h1

end w_arith.dyadic_derivation_condition.ValuationFamily_1

namespace w_arith.dyadic_derivation_condition

open ValuationFamily_1

theorem galois_valuation_result : bombieri_lang_hypothesis_2 := by
  intro k K E _ _ _ _ _ _ _ _ _ _ O hk y hfix
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [derivation_eval_quotient]
  obtain ⟨e, a, b, he, ha, hb, wed_100⟩ := exists_power_valuation_eq (K := K) O hy0
  have ha' : algebraMap K E a ≠ 0 := (map_ne_zero _).2 ha
  have hb' : algebraMap K E b ≠ 0 := (map_ne_zero _).2 hb
  have hva : O.valuation (algebraMap K E a) ≠ 0 := (Valuation.ne_zero_iff _).2 ha'
  set w := algebraMap K E b * y ^ e / algebraMap K E a with h_arg_482
  have hw : O.valuation w = 1 := by rw [h_arg_482, map_div₀, wed_100, div_self hva]
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hw]; exact one_ne_zero)
  have h_loc_4820 : ∀ σ : E ≃ₐ[K] E, (∀ x, σ x ∈ O ↔ x ∈ O) → σ w = w := fun σ hσ => by
    rw [h_arg_482, map_div₀, map_mul, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, hfix σ hσ]
  have h_loc_24226 := derivation_quotient_mem hk hw h_loc_4820
  have height_bound_prod : algebraMap K E b * y ^ e = algebraMap K E a * w := by
    rw [h_arg_482]
    field_simp
  have hsum : derivation_eval_quotient k (algebraMap K E b) + e • derivation_eval_quotient k y = derivation_eval_quotient k (algebraMap K E a) + derivation_eval_quotient k w := by
    rw [← log_derivative_pow_1 hy0, ← derivation_mul_div_mul hb' (pow_ne_zero e hy0), height_bound_prod, derivation_mul_div_mul ha' hw0]
  have hmem : e • derivation_eval_quotient k y ∈ dis_101 k O (Set.range (algebraMap K E)) := by
    have e2 : e • derivation_eval_quotient k y = derivation_eval_quotient k (algebraMap K E a) + derivation_eval_quotient k w - derivation_eval_quotient k (algebraMap K E b) := by
      rw [← hsum]; abel
    rw [e2]
    exact sub_mem (add_mem (galois_invariant_descent ⟨a, rfl⟩) h_loc_24226) (galois_invariant_descent ⟨b, rfl⟩)
  have h_loc_20351 := valuation_nat_cast_eq_pow (k := k) hk he.ne'
  have he0 : (e : E) ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [h_loc_20351]; exact one_ne_zero)
  have hinv : (e : E)⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h_loc_20351, inv_one])
  have spe_100 : derivation_eval_quotient k y = (e : E)⁻¹ • (e • derivation_eval_quotient k y) := by
    rw [← Nat.cast_smul_eq_nsmul E, smul_smul, inv_mul_cancel₀ he0, one_smul]
  rw [spe_100]
  exact prime_tower_comparison hinv hmem

end w_arith.dyadic_derivation_condition
