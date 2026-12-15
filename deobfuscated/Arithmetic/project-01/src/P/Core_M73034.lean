import P.NumberFieldCoordinateConditions_M62711
import P.CoordinateDerivativeOfSimpleRoot_M13457
set_option autoImplicit false

theorem CanonicalHeights_1.P.min : CanonicalHeights_1.annihilator_analytic_continuation_condition := fun _ M _ e s h => CanonicalHeights_1.P.LatticeDeterminantBounds.min M e s h
