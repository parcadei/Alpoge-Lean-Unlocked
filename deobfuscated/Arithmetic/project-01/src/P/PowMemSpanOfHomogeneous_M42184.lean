import P.WeightedIrreducibilityBounds_M10298
import P.ExistsChartForParameterFiber_M44142
set_option autoImplicit false

theorem CanonicalHeights_1.P.pow_mem_span_of_homogeneous : CanonicalHeights_1.prime_field_condition_10 := by
  intro ι Z _ x β e K ne inj cut cl f
  lift K to Finset Z using f
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_le.2 (CanonicalHeights_1.P.PolynomialDegree_3.prime_specialization_of_uniformizer x β e K inj cut (fun _ h => cl h) ne)
