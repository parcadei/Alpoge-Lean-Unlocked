import P.NumberFieldCoordinateConditions_M62711
import P.ExistsMultipleOfEigenvalueMem_M53558
set_option autoImplicit false

theorem CanonicalHeights_1.P.lie_102 (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) : CanonicalHeights_1.intermediate_field_valuation_extension_property := fun T _ q _ p h =>
  ⟨CanonicalHeights_1.P.prime_transform_condition.low p.1 (ql T q p).1 h, CanonicalHeights_1.P.prime_transform_condition.lie_102 p.1 (ql T q p).1 h p.2 (ql T q p).2.1⟩
