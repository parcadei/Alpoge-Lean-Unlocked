module
public import P.AffineRatioCoverPointCoordinates_M24388

@[expose] public section

namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

theorem finset_bound_1 : finite_measure_condition_21 := by
  intro I I' s c h
  unfold integer_pair_count
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Fintype.piFinset_subset _ _ fun _ => h))

end w_arith.PolynomialMeasure_10.PrimeAverages_1
