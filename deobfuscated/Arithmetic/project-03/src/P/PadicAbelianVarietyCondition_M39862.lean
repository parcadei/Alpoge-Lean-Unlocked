import Mathlib

namespace int_106

open Height
section MarkedSubalgebraFamily
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def padic_abelian_variety_condition : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end MarkedSubalgebraFamily

end int_106
