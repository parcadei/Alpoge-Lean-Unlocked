import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PadicAbelianVarietyCondition_M39862
import Mathlib

namespace int_106

open Height
section MarkedSubalgebraFamily
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

variable {k}

def prime_field_element_condition (z : k) : Prop := ∀ ι : k →+* PadicAlgCl p, ‖ι z‖ = 1

end MarkedSubalgebraFamily

end int_106
