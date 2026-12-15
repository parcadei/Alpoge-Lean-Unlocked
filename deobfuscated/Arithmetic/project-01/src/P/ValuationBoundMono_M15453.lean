module
public import P.NumberFieldValuationHypothesis_M79652

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.common_multiplier_for_bounded_degree

variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_bound_mono_2 {b : ι → K} {e e' : ℕ} {f : K} (h : e ≤ e') (hf : bounded_degree_over k b e f) :
    bounded_degree_over k b e' f := by
  intro O hO B hB hb
  exact (hf O hO B hB hb).trans (pow_le_pow_right₀ hB h)

theorem valuation_bound_aeval_total_degree (b : ι → K) (Q : MvPolynomial ι k) :
    bounded_degree_over k b Q.totalDegree (MvPolynomial.aeval b Q) := by
  intro O hO B hB hb
  conv_lhs => rw [Q.as_sum, map_sum]
  refine Valuation.map_sum_le _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, Valuation.map_mul, Finsupp.prod, map_prod]
  calc O.valuation (algebraMap k K (Q.coeff m)) * ∏ i ∈ m.support, O.valuation (b i ^ m i)
      ≤ 1 * ∏ i ∈ m.support, B ^ m i := by
        refine mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)
        rw [Valuation.map_pow]
        exact pow_le_pow_left' (hb i) _
    _ = B ^ (m.sum fun _ e => e) := by rw [one_mul, Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ B ^ Q.totalDegree := pow_le_pow_right₀ hB (MvPolynomial.le_totalDegree hm)

theorem exists_valuation_bound_of_mem_adjoin {b : ι → K} {f : K} (hf : f ∈ Algebra.adjoin k (Set.range b)) :
    ∃ e, bounded_degree_over k b e f := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨Q, rfl⟩ := hf
  exact ⟨Q.totalDegree, valuation_bound_aeval_total_degree b Q⟩

end w_arith.MonotoneChainCompleteness.common_multiplier_for_bounded_degree
