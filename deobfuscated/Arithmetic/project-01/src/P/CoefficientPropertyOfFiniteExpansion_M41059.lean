import P.NumberFieldCoordinateConditions_M62711
import P.ExistsSubstHomPreservingConstant_M31384
set_option autoImplicit false

theorem CanonicalHeights_1.P.coefficient_property_of_finite_expansion : CanonicalHeights_1.integer_polynomial_root_and_separation_bounds := fun _ _ _ _ _ L _ _ _ _ c nonarchimedean_sum_le_one_mul g valuation_nat_cast_eq_one_of_ne_zero hn cg =>
  CanonicalHeights_1.P.FilteredValuationUnit.prime_specialization_of_uniformizer nonarchimedean_sum_le_one_mul (L := L) c.ne (fun a b => (c.add a b).imp fun _ h q => congrFun h.2 q) g.1 g.2 valuation_nat_cast_eq_one_of_ne_zero hn cg
