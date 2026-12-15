import P.KaehlerDifferentialEval_M15794

namespace w_arith.dyadic_derivation_condition.DyadicValuations

open Polynomial

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k E] [Algebra K E]

private theorem derivation_mul_div_mul {y z : E} (hy : y ≠ 0) (hz : z ≠ 0) :
    derivation_eval_quotient k (y * z) = derivation_eval_quotient k y + derivation_eval_quotient k z := by
  simp only [derivation_eval_quotient, Derivation.leibniz, smul_add, smul_smul, mul_inv_rev]
  rw [add_comm]
  congr 2 <;> field_simp

private theorem derivation_eval_pow_mem (O : ValuationSubring E) {T : Set E} {γ : E} (hγ : γ ≠ 0)
    (h_le_479 : derivation_eval_quotient k γ ∈ dis_101 k O T) (n : ℕ) : derivation_eval_quotient k (γ ^ n) ∈ dis_101 k O T := by
  induction n with
  | zero => simp [derivation_eval_quotient]
  | succ n ih =>
    rw [pow_succ, derivation_mul_div_mul (pow_ne_zero n hγ) hγ]
    exact add_mem ih h_le_479

private theorem inv_smul_differential_mem (O : ValuationSubring E) {T : Set E} {x y : E}
    (hy : derivation_eval_quotient k y ∈ dis_101 k O T) (wed_100 : O.valuation y ≤ O.valuation x) :
    x⁻¹ • KaehlerDifferential.D k E y ∈ dis_101 k O T := by
  have hD : KaehlerDifferential.D k E y = y • derivation_eval_quotient k y := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · rw [derivation_eval_quotient, smul_smul, mul_inv_cancel₀ hy0, one_smul]
  have hO : x⁻¹ * y ∈ O := by
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [O.zero_mem]
    · rw [← O.valuation_le_one_iff, map_mul]
      calc O.valuation x⁻¹ * O.valuation y ≤ O.valuation x⁻¹ * O.valuation x := by gcongr
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  rw [hD, smul_smul]
  exact (dis_101 k O T).smul_mem (⟨x⁻¹ * y, hO⟩ : O) hy

theorem galois_difference_valuation_estimate
    [FiniteDimensional K E] [IsGalois K E] (O : ValuationSubring E)
    (hσ : ∀ (σ : E ≃ₐ[K] E) x, σ x ∈ O ↔ x ∈ O)
    {γ : E} (hγ : γ ≠ 0) (hsep : ∀ σ : E ≃ₐ[K] E, σ γ = γ ∨ O.valuation (σ γ - γ) = O.valuation γ)
    {x : E} (hx : x ∈ IntermediateField.adjoin K {γ}) :
    derivation_eval_quotient k x ∈ dis_101 k O (Set.range (algebraMap K E)) := by
  classical
  have hint : IsIntegral K γ := IsIntegral.of_finite K γ
  obtain ⟨q, exists_weighted_homogeneous_monic_relation, rfl⟩ : ∃ q : K[X], q.natDegree < (minpoly K γ).natDegree ∧ aeval γ q = x := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q₀, rfl⟩ := hx
    exact ⟨q₀ %ₘ minpoly K γ, natDegree_modByMonic_lt _ (minpoly.monic hint) (minpoly.ne_one K γ),
      aeval_modByMonic_eq_self_of_root (minpoly.aeval K γ)⟩
  obtain ⟨hcard, scaled_root_bound, h_mem_1658, hS⟩ := minpoly_derivative_of_separated_conjugates O hσ hsep
  have hbound :
      ∀ j, O.valuation (algebraMap K E (q.coeff j) * γ ^ j) ≤ O.valuation (aeval γ q) := by
    intro j
    have h := interpolation_of_separated_roots O _ hγ h_mem_1658 hS
      (p := q.map (algebraMap K E)) (by rw [natDegree_map, hcard]; exact exists_weighted_homogeneous_monic_relation)
      (M := O.valuation (aeval γ q)) ?_ j
    · rwa [coeff_map] at h
    · intro r hr
      obtain ⟨σ, rfl⟩ := scaled_root_bound r hr
      rw [eval_map_algebraMap, aeval_algHom_apply]
      exact (valuation_alg_equiv_eq O σ (hσ σ) _).le
  have h_le_479 := log_derivative_mem_valuation (k := k) O hσ hγ hsep
  have hsum := aeval_eq_sum_range (p := q) γ
  simp_rw [Algebra.smul_def] at hsum
  rw [derivation_eval_quotient]
  conv => enter [2, 2, 2]; rw [hsum]
  rw [map_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun j _ => inv_smul_differential_mem O ?_ (hsum ▸ hbound j)
  rcases eq_or_ne (q.coeff j) 0 with h0 | h0
  · simp [h0, derivation_eval_quotient]
  · rw [derivation_mul_div_mul ((_root_.map_ne_zero _).mpr h0) (pow_ne_zero j hγ)]
    exact add_mem (Submodule.subset_span ⟨_, ⟨q.coeff j, rfl⟩, rfl⟩) (derivation_eval_pow_mem O hγ h_le_479 j)

end w_arith.dyadic_derivation_condition.DyadicValuations
