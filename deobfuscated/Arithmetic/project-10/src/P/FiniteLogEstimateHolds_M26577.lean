import P.FiniteSetLogBound_M62387
import P.FueterPolyaConjectureHolds_M93867
import P.HeightBoundOfDegreewiseEstimate_M26213

namespace w_arith.Tow_100
open AbcStatement_1

theorem natural_inequality_mono_1 {ε K K' : ℝ} (hK : K ≤ K') (h : NaturalInequalityAt_1 ε K) : NaturalInequalityAt_1 ε K' := by
  intro a b c ha hb hab habc
  refine (h a b c ha hb hab habc).trans ?_
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem twice_tower_le_tower_succ (x : ℕ) : 2 * tower_1 3 x ≤ tower_1 3 (x + 1) := by
  have h : tower_1 2 x + 1 ≤ tower_1 2 (x + 1) := E.finite_set_log_bound.add_tower_le_tower_add 2 x 1
  calc 2 * tower_1 3 x = 2 ^ (tower_1 2 x + 1) := by
        rw [pow_succ, mul_comm]; rfl
    _ ≤ 2 ^ tower_1 2 (x + 1) := Nat.pow_le_pow_right two_pos h
    _ = tower_1 3 (x + 1) := rfl

theorem three_pow_le_tower_succ {A x : ℕ} (hA : A < tower_1 3 x) : 3 ^ A ≤ tower_1 4 (x + 1) := by
  calc 3 ^ A ≤ 4 ^ A := Nat.pow_le_pow_left (by norm_num) A
    _ = 2 ^ (2 * A) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ tower_1 3 (x + 1) :=
        Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left 2 hA.le).trans (twice_tower_le_tower_succ x))
    _ = tower_1 4 (x + 1) := rfl

theorem finite_log_estimate_holds_1 : finite_log_estimate := by
  intro n A x hA h
  refine natural_inequality_mono_1 ?_ (E.MultiplicativeMajorantFamily.natural_abc_inequality_of_auxiliary_bounds n A h)
  exact_mod_cast three_pow_le_tower_succ hA

end w_arith.Tow_100
