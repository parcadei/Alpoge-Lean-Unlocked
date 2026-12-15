import P.EtaleSolution_M71087
import P.Tower_M26075

namespace w_arith.RelativeForm_1
open NumberField Module AbcStatement_1

def RelativeAt_1 (r n C E : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
  finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
      C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

def relative_abc_condition : Prop := ∀ r n : ℕ, RelativeAt_1 r n (tower_1 3 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))
  (tower_1 2 ((r + 3).factorial ^ (80 * (r + 1)) * (n + 2) ^ (r + 1)))

end w_arith.RelativeForm_1
