import P.LogBoundOfPlaceEstimates_M08044
import P.FiniteLogEstimateHolds_M26577

namespace w_arith.triple_place_condition
open AbcStatement_1

theorem finite_log_estimate_holds_1 : finite_log_estimate := by
  intro n A x hA h
  refine Tow_100.natural_inequality_mono_1 ?_ (E.MultiplicativeMajorantFamily.natural_abc_inequality_of_auxiliary_bounds n A h)
  have h₁ : tower_1 1 x + 1 ≤ tower_1 1 (x + 1) := E.finite_set_log_bound.add_tower_le_tower_add 1 x 1
  have h₂ : 2 * tower_1 2 x ≤ tower_1 2 (x + 1) :=
    calc 2 * tower_1 2 x = 2 ^ (tower_1 1 x + 1) := by rw [pow_succ, mul_comm]; rfl
      _ ≤ 2 ^ tower_1 1 (x + 1) := Nat.pow_le_pow_right two_pos h₁
  have h₃ : 3 ^ A ≤ tower_1 3 (x + 1) :=
    calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
      _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ tower_1 2 (x + 1) := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans h₂)
  exact_mod_cast h₃

end w_arith.triple_place_condition
