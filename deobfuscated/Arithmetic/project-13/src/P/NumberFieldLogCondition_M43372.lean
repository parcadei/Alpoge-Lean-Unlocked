import P.EtaleSolution_M71087
import P.Tower_M26075

namespace w_arith.AllDegreesForm_1.Bounded_1
open NumberField Module AbcStatement_1

def number_field_log_condition_1 : Prop := ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ht x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical_1 x + (tower_1 3 (2 ^ 13 * (t + 2)) : ℕ) *
    (Real.log |(discr F : ℝ)| / finrank ℚ F + (1 + Real.log (finrank ℚ F)) ^ tower_1 2 (2 ^ 11 * (t + 2)))

end w_arith.AllDegreesForm_1.Bounded_1
