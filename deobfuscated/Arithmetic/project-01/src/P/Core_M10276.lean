import P.WeightedIrreducibilityBounds_M10298
import P.ExistsUniformValuationBoundOfIsAlgebra_M69913
set_option autoImplicit false

theorem CanonicalHeights_1.P.row (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (exists_homogeneous_decomposition_2 : CanonicalHeights_1.number_field_absolute_bound_4) : CanonicalHeights_1.prime_decomposition_condition_2 := fun _ _ _ _ _ _ _ _ _ _ _ _ m =>
  m.tor.exact.elim fun L h ν a b hb => CanonicalHeights_1.P.bounded_block_product_decomposition.exists_quartic_duplication_matrix canonical_height_bound exists_homogeneous_decomposition_2 (m.ext L h) m.cut m.le.1 ν a b hb
