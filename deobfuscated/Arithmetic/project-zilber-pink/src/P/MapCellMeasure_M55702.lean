import P.IntegerLogSizeInfinitePlaceLaws_M20832

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
open MvPolynomial

theorem map_cell_measure : finite_rank_condition := by
  intro ι s R R' _ _ σ w E U
  unfold weighted_homogenization
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility
