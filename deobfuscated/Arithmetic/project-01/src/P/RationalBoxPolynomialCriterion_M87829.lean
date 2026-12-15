import Mathlib
import P.BinaryPolynomial_M57542
import P.ExistsRationalRepresentation_M98815

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

namespace C

theorem rational_box_polynomial_criterion : NumberFieldPolynomials_1.RationalBoxApproximation.exists_rational_representation := by
  intro L _ m O₁ O₂ h1 h2
  exact NumberFieldPolynomials_1.exists_rational_representation h1 h2

end C

end NumberFieldPolynomials_1
