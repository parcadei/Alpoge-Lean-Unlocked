import P.Siegel_M34861
import P.WeierstrassLevelStructure_M40062

namespace w_arith.IntegralPoints_1.AllDegrees_1
open AllDegreesForm_1 Module

def uniform_coordinate_bound : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * fieldTerm_1 F ≤ J → arithmetic_polynomial_bound_condition_1 F (Fin 5) (Fin 2) 2 1 k B J

theorem log_field_height_le_field_term (F : Type) [Field F] [NumberField F] : logarithmic_field_height F ≤ fieldTerm_1 F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end w_arith.IntegralPoints_1.AllDegrees_1
