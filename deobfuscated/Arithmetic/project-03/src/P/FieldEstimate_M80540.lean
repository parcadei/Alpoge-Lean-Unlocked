module
public import P.AugmentedCoordinateVector_M43861
public import P.RealCastFinrankRatPos_M08399

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem field_estimate : finite_set_log_condition := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have complex_linear_part_basis : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (log_height_estimate K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, complex_linear_part_basis, h2]
  simp

end w_arith.Roth_1.Subspace_1
