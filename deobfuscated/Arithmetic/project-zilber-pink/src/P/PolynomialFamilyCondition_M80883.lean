import Mathlib
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G

open MvPolynomial

def polynomial_family_condition_42 : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(residue_matrix_condition_6.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      coefficient_complexity ((⇑(residue_matrix_condition_6.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end residue_matrix_condition_6.G
