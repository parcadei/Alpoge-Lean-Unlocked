import P.ModelLiftingPrinciples_M96061

namespace w_arith.dyadic_derivation_condition.RationalCoordinates

open w_arith.V.SchemeSetting_1

theorem valuation_le_one_of_monic_relation_1 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K}
    (Δ : GradedEquationFamily Y) (O : ValuationSubring K) (hk : ∀ a : k, algebraMap k K a ∈ O) {j : Fin Δ.count} {z : K}
    (hz : Δ.IntegralMonicRelation O j z) : O.valuation z ≤ 1 := by
  obtain ⟨b, l, hO, wed_100, -⟩ := hz
  rw [wed_100, ValuationSubring.valuation_le_one_iff, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    Finset.sum_div]
  refine sum_mem fun m hm => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, m i = Δ.deg j := by
    have h := Δ.homogeneous j l (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  rw [← exists_weighted_homogeneous_monic_relation, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  simp_rw [← div_pow]
  exact mul_mem (hk _) (prod_mem fun i _ => pow_mem (hO i) _)

end w_arith.dyadic_derivation_condition.RationalCoordinates
