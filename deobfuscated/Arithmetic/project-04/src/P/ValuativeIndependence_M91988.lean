module
public import P.ValuationConditionOfWeightedFrame_M43492
public import P.FiniteDimensionalOverAdjoin_M78418
public import P.AdjoinBasisEstimate_M97309

@[expose] public section

namespace w_arith.MonotoneChainCompleteness

open valuative_independence_criterion in
theorem valuative_independence : valuative_independence_criterion := by
  intro hden trace_bound_of_entry_bounds k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    finite_dimensional_over_adjoin hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, tan_101, h_loc_7045⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : bounded_degree_over k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using h_loc_7045 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, bounded_degree_over k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using h_loc_7045 (Sum.inl i)
  have h_lt_1021 : ∀ a, bounded_degree_over k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using h_loc_7045 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => tan_101 (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have mem_adjoint_orbit_approximation_1 : ∀ j a, bounded_degree_over k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    valuation_condition_of_weighted_frame hq hqb (h_lt_1021 a) (hfb j)
  choose Q h_le_3407 h_loc_22787 using fun j a => trace_bound_of_entry_bounds k K n (c * (e + 1)) τ _ hτ.1 (mem_adjoint_orbit_approximation_1 j a)
  have hN := adjoin_basis_estimate β (pow_ne_zero (e + 1) hs0) hf Q h_le_3407 h_loc_22787
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end w_arith.MonotoneChainCompleteness
