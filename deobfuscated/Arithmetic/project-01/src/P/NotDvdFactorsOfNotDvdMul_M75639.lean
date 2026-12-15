import Mathlib
import P.NumberFieldCoordinateConditions_M42693
import P.RingOperationFiltration_M70707

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_6
open MvPolynomial E291425
noncomputable section

theorem not_dvd_factors_of_not_dvd_mul {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end ValuedFieldExtensions_6
