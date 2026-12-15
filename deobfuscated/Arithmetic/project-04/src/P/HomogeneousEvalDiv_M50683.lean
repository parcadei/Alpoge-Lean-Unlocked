import P.FiltrationBreakpoints_M06414

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial HeightTransfer_1

theorem homogeneous_eval_div_1 {K : Type} [Field K] {N e : ℕ} {P : MvPolynomial (Fin N) ℤ}
    (hP : P.IsHomogeneous e) (x : Fin N → K) (c : K) : aeval (fun i => x i / c) P = aeval x P / c ^ e := by
  simp only [aeval_def, eval₂_eq', Finset.sum_div]
  refine Finset.sum_congr rfl fun s hs => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, s i = e := by
    have h := hP (mem_support_iff.1 hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← exists_weighted_homogeneous_monic_relation]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem polynomial_valuation_bound_25 : finite_valuation_bound_6 := by
  intro hB M r e X B hn hhom hgen
  refine hB M r (M + 1) r e X B ℚ (fun j => map (algebraMap ℤ ℚ) (B j)) X.x hn hgen fun O b hb hoff => ?_
  intro b' hb' hi'
  obtain ⟨j, hj⟩ := hoff
  refine ⟨j, ?_⟩
  rw [homogeneous_eval_div_1 (hhom j)] at hj
  have wed_100 : ∀ {a c : Fin (M + 1)}, X.x c ≠ 0 → X.x a / X.x c ∈ O →
      O.valuation (X.x a) ≤ O.valuation (X.x c) := by
    intro a c hc h
    rw [← O.valuation_le_one_iff, map_div₀] at h
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc))).1 h
  have heq : O.valuation (X.x b) = O.valuation (X.x b') := le_antisymm (wed_100 hb' (hi' b)) (wed_100 hb.2.1 (hb.2.2 b'))
  rw [aeval_map_algebraMap, map_div₀, map_pow, ← heq, ← map_pow, ← map_div₀, hj]

end w_arith.ValuedPolynomialExtensions
