module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ValuationCriterionOfAdjoin_M91745
public import P.AlgebraicIndependentUpdateInv_M86228
public import P.ScaledAevalMemAdjoin_M65572

@[expose] public section
namespace w_arith.MonotoneChainCompleteness

theorem exists_trace_polynomial : trace_polynomial_representation := by
  intro k K _ _ _ n e τ f hτ hf
  classical
  have combine_arithmetic_bounds : ∀ (O : ValuationSubring K) (x : K), x ∈ O → O.valuation x ≤ 1 := fun O x hx =>
    (O.valuation_le_one_iff x).2 hx
  have h0 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → (∀ i, τ i ∈ O) → f ∈ O := by
    intro O hk hO
    have := hf O hk 1 le_rfl fun i => combine_arithmetic_bounds O _ (hO i)
    rw [one_pow] at this
    exact (O.valuation_le_one_iff f).1 this
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin n) k,
      MvPolynomial.aeval τ P = (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) := by
    have := trace_polynomial_representation.valuation_criterion_of_adjoin hτ rfl h0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP⟩
  refine ⟨P, fun i => ?_, hP.symm⟩
  have eva_108 : τ i ≠ 0 := hτ.ne_zero i
  have hmem : (τ i)⁻¹ ^ e ∈ IntermediateField.adjoin k (Set.range τ) :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))) e
  have h1 : ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) →
      (∀ j, Function.update τ i (τ i)⁻¹ j ∈ O) → f * (τ i)⁻¹ ^ e ∈ O := by
    intro O hk hO
    have hi : O.valuation (τ i)⁻¹ ≤ 1 := combine_arithmetic_bounds O _ (by simpa using hO i)
    rw [map_inv₀] at hi
    have hpos : O.valuation (τ i) ≠ 0 := by simpa using eva_108
    have hB : 1 ≤ O.valuation (τ i) := (inv_le_one₀ (zero_lt_iff.2 hpos)).1 hi
    have hb : ∀ j, O.valuation (τ j) ≤ O.valuation (τ i) := by
      intro j
      by_cases hj : j = i
      · rw [hj]
      · exact (combine_arithmetic_bounds O _ (by simpa [Function.update_of_ne hj] using hO j)).trans hB
    have hf' := hf O hk _ hB hb
    rw [← O.valuation_le_one_iff, map_mul, map_pow, map_inv₀, inv_pow]
    exact mul_inv_le_one_of_le₀ hf' zero_le
  have h2 := trace_polynomial_representation.valuation_criterion_of_adjoin (trace_polynomial_representation.algebraic_independent_update_inv hτ i)
    (trace_polynomial_representation.adjoin_update_inv_eq τ i).symm h1
  let c : IntermediateField.adjoin k (Set.range τ) := ⟨(τ i)⁻¹ ^ e, hmem⟩
  have aeval_smul_of_homogeneous_2 : f * (τ i)⁻¹ ^ e = c • f := by
    rw [mul_comm]; rfl
  rw [aeval_smul_of_homogeneous_2, LinearMap.map_smul, smul_eq_mul, IntermediateField.coe_mul, ← hP, mul_comm] at h2
  exact trace_polynomial_representation.scaled_aeval_mem_adjoin hτ i e P h2

end w_arith.MonotoneChainCompleteness
