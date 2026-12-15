import P.Tower_M26075
import P.ConstantH_M44363
import P.TotalDegreeConstAndCoeffLe_M28530

namespace w_arith.E
open translated_modular_norm AbcStatement_1

namespace finite_set_log_bound

theorem add_tower_le_tower_add (h y c : ℕ) : tower_1 h y + c ≤ tower_1 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower_1 h y := Nat.two_pow_pos _
    rw [tower_1, pow_add]
    nlinarith

theorem tower_monotone (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower_1 h y ≤ tower_1 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (add_tower_le_tower_add h y c)

theorem self_le_tower (h y : ℕ) : y ≤ tower_1 h y := by
  simpa using (Nat.le_add_left y _).trans (add_tower_le_tower_add h 0 y)

def rooted_direction_relation (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower_1 h (y + c)

variable {h y c c' a b : ℕ}

theorem rooted_direction_relation.mono (ha : rooted_direction_relation h y c a) (hc : c ≤ c') : rooted_direction_relation h y c' a :=
  ha.trans (tower_monotone (h + 2) (Nat.add_le_add_left hc y))
theorem rooted_direction_relation.hei_100 (ha : rooted_direction_relation h y c a) (hb : b ≤ a) : rooted_direction_relation h y c b := hb.trans ha
theorem filtered_model_lift_of_le_pow (ha : a ≤ 2 ^ (y + c)) : rooted_direction_relation h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (self_le_tower (h + 1) _))
theorem nat_bound_of_large_parameter (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : rooted_direction_relation h y 0 a :=
  filtered_model_lift_of_le_pow (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem rooted_direction_relation.pow (ha : rooted_direction_relation h y c a) (e : ℕ) : rooted_direction_relation h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (add_tower_le_tower_add h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem rooted_direction_relation.mul (ha : rooted_direction_relation h y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation h y (max c c' + 2) (a * b) :=
  (rooted_direction_relation.pow (a := 2 ^ 2 ^ tower_1 h (y + max c c')) le_rfl 2).hei_100
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem rooted_direction_relation.add (ha : rooted_direction_relation h y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation h y (max c c' + 2) (a + b) := by
  refine (rooted_direction_relation.pow (a := 2 ^ 2 ^ tower_1 h (y + max c c')) le_rfl 2).hei_100
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem rooted_direction_relation.exp (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem rooted_direction_relation.up (ha : rooted_direction_relation h y c a) : rooted_direction_relation (h + 1) y c a := ha.exp.hei_100 Nat.lt_two_pow_self.le
theorem rooted_direction_relation.compare_scaled_points (ha : rooted_direction_relation (h + 1) y c a) (hb : rooted_direction_relation h y c' b) : rooted_direction_relation (h + 1) y (max c c' + 2) (a ^ b) :=
  (rooted_direction_relation.mul (a := 2 ^ 2 ^ tower_1 h (y + c)) le_rfl hb).exp.hei_100
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem rooted_direction_relation.prime_condition_change_point (ha : rooted_direction_relation h y c a) : rooted_direction_relation h (y + c) 0 a := ha
theorem rooted_direction_relation.filtered_model_lift_add (ha : rooted_direction_relation h (y + c) c' a) : rooted_direction_relation h y (c + c') a := by
  rwa [rooted_direction_relation, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : rooted_direction_relation h y 0 k)
include hy hk

omit hy hk

theorem core_size_succ_le_pow (S N : ℕ) : ValuationOperatorBounds.core_size_bound S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [ValuationOperatorBounds.core_size_bound]
  | succ S ih =>
    rw [ValuationOperatorBounds.core_size_bound, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [ValuationOperatorBounds.pow_mul_pow_mem, ValuationOperatorBounds.core_size_bound]
    nlinarith

end finite_set_log_bound
open finite_set_log_bound

end w_arith.E
