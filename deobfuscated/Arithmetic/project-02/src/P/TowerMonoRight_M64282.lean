module
public import P.Tower_M26075

public section

namespace w_arith.LogarithmicHeights_1.NaturalArithmetic
open AbcStatement_1

theorem le_tower : ∀ (h y : ℕ), y ≤ tower_1 h y
  | 0, _ => le_rfl
  | h + 1, y => (le_tower h y).trans Nat.lt_two_pow_self.le

theorem tower_mono_right : ∀ (h : ℕ) {y z : ℕ}, y ≤ z → tower_1 h y ≤ tower_1 h z
  | 0, _, _, hyz => hyz
  | h + 1, _, _, hyz => Nat.pow_le_pow_right (by norm_num) (tower_mono_right h hyz)

theorem tower_lt_succ : ∀ (h y : ℕ), tower_1 h y < tower_1 h (y + 1)
  | 0, y => Nat.lt_succ_self y
  | h + 1, y => Nat.pow_lt_pow_right (by norm_num) (tower_lt_succ h y)

theorem tower_comp_eq_tower_add (k y : ℕ) : ∀ h, tower_1 h (tower_1 k y) = tower_1 (h + k) y
  | 0 => by rw [Nat.zero_add]; rfl
  | h + 1 => by
    rw [Nat.add_right_comm h 1 k]
    exact congrArg (2 ^ ·) (tower_comp_eq_tower_add k y h)

theorem two_mul_tower_le_tower_succ (h y : ℕ) : 2 * tower_1 (h + 1) y ≤ tower_1 (h + 1) (y + 1) := by
  change 2 * 2 ^ tower_1 h y ≤ 2 ^ tower_1 h (y + 1)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by norm_num) (tower_lt_succ h y)

theorem tower_sq_le_tower_succ (h y : ℕ) : tower_1 (h + 2) y * tower_1 (h + 2) y ≤ tower_1 (h + 2) (y + 1) := by
  change 2 ^ tower_1 (h + 1) y * 2 ^ tower_1 (h + 1) y ≤ 2 ^ tower_1 (h + 1) (y + 1)
  rw [← pow_add, ← two_mul]
  exact Nat.pow_le_pow_right (by norm_num) (two_mul_tower_le_tower_succ h y)

variable {h h' y y' z a b n : ℕ}

theorem le_tower_2 (hn : n ≤ y) : n ≤ tower_1 h y := hn.trans (le_tower h y)

theorem le_tower_mono (ha : a ≤ tower_1 h y) (hh : h ≤ h') (hyz : y ≤ z) : a ≤ tower_1 h' z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine (ha.trans (tower_mono_right h hyz)).trans ?_
  rw [Nat.add_comm, ← tower_comp_eq_tower_add]
  exact le_tower k _

theorem add_one_le_tower_of_le_of_add_one_le (ha : a ≤ tower_1 h y) (hyz : y + 1 ≤ z) : a + 1 ≤ tower_1 h z :=
  (Nat.succ_le_of_lt (lt_of_le_of_lt ha (tower_lt_succ h y))).trans (tower_mono_right h hyz)

theorem add_le_tower_succ (ha : a ≤ tower_1 (h + 1) y) (hb : b ≤ tower_1 (h + 1) y') (hyz : y + 1 ≤ z)
    (h_le_3334 : y' + 1 ≤ z) : a + b ≤ tower_1 (h + 1) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  have ha' := ha.trans (tower_mono_right (h + 1) (show y ≤ w by omega))
  have hb' := hb.trans (tower_mono_right (h + 1) (show y' ≤ w by omega))
  have := two_mul_tower_le_tower_succ h w
  omega

theorem mul_le_tower_of_succ_le (ha : a ≤ tower_1 (h + 2) y) (hb : b ≤ tower_1 (h + 2) y') (hyz : y + 1 ≤ z)
    (h_le_3334 : y' + 1 ≤ z) : a * b ≤ tower_1 (h + 2) z := by
  obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
  exact (Nat.mul_le_mul (ha.trans (tower_mono_right (h + 2) (show y ≤ w by omega)))
    (hb.trans (tower_mono_right (h + 2) (show y' ≤ w by omega)))).trans (tower_sq_le_tower_succ h w)

theorem pow_le_tower_succ_1 (ha : a ≤ tower_1 h y) : 2 ^ a ≤ tower_1 (h + 1) y :=
  Nat.pow_le_pow_right (by norm_num) ha

end w_arith.LogarithmicHeights_1.NaturalArithmetic
