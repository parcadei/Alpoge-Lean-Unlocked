import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ExistsMinimalPrimeSeparators_M90290

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

theorem even_theta_compatible : even_theta_relations_compatibility := by
  obtain ⟨κ, -, h⟩ := differential_continuity_condition_7.weighted_norm_bound.exists_bounded_integer_relation_2
  intro N hN
  obtain ⟨a, d, D, -, -, -, -, h5⟩ := h N hN
  refine ⟨∑ p ∈ Finset.range (N ^ 4 + 1) ×ˢ Finset.range (N ^ 4 + 1),
    MvPolynomial.monomial (Finsupp.single 0 p.2 + Finsupp.single 1 p.1) (a p : ℚ), ?_, fun x y => ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun p hp =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : p.2 + p.1 ≤ 2 * N ^ 4 := by omega
    simpa [Fin.sum_univ_two] using ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  · rw [← h5, map_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun p _ => ?_)
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [Fin.prod_univ_two, mul_assoc]

end AnalyticFieldExtensions_2
