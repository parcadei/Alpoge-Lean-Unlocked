import P.WeightedIrreducibilityBounds_M10298
import P.RowDependenceOrExistsInvertibleMinor_M36119
set_option autoImplicit false

open CanonicalHeights_1.P.finset_condition_5 in
theorem CanonicalHeights_1.P.exists_ratio_generators : CanonicalHeights_1.prime_distribution_condition_2 := by
  unfold CanonicalHeights_1.prime_distribution_condition_2
  intro Z J _ f A B h
  exact prime_specialization_of_uniformizer f A B h
