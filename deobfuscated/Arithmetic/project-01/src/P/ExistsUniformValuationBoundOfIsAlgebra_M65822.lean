import Mathlib
set_option autoImplicit false

namespace CanonicalHeights_1.P.NaturalArithmetic_2
variable {m n a b z : ℕ}

theorem up : id ≤ fun x : ℕ => 2 ^ x := fun _ => Nat.lt_two_pow_self.le
theorem local_congruence_of_intertwining : Monotone fun x : ℕ => 2 ^ x := fun _ _ h => Nat.pow_le_pow_right two_pos h
theorem mono (h : m ≤ n) (k : a ≤ b) : (2 ^ ·)^[m] a ≤ (2 ^ ·)^[n] b := (Function.monotone_iterate_of_id_le up h a).trans (local_congruence_of_intertwining.iterate n k)
theorem le (n a : ℕ) : a ≤ (2 ^ ·)^[n] a := Function.id_le_iterate_of_id_le up n a
theorem exists_rescaled_parameter_bounds (a : ℕ) : a + a ≤ 2 ^ a := (two_mul a).ge.trans (Nat.mul_le_pow (by decide) a)

theorem exists_uniform_valuation_bound_of_is_algebraic (h : a ≤ (2 ^ ·)^[n] z) (k : b ≤ (2 ^ ·)^[n] z) : a ^ b ≤ (2 ^ ·)^[n + 1 + 1 + 1] z := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
  generalize (2 ^ ·)^[n] z = y at h k
  calc a ^ b ≤ (2 ^ y) ^ y := (Nat.pow_le_pow_left (h.trans (up y)) b).trans (Nat.pow_le_pow_right (Nat.two_pow_pos y) k)
    _ = 2 ^ (y * y) := (pow_mul 2 y y).symm
    _ ≤ _ := local_congruence_of_intertwining ((Nat.mul_le_mul (up y) (up y)).trans ((pow_add 2 y y).ge.trans (local_congruence_of_intertwining (exists_rescaled_parameter_bounds y))))

theorem factorial_mem_prime_of_log_norm_bound (h : a ≤ (2 ^ ·)^[n] z) (l : n + 15 ≤ m) : (a ^ a ^ a ^ a ^ a).factorial ≤ (2 ^ ·)^[m] z := by
  have s : ∀ j, n ≤ j → a ≤ (2 ^ ·)^[j] z := fun j w => h.trans (mono w le_rfl)
  have p := exists_uniform_valuation_bound_of_is_algebraic (s _ (by omega)) (exists_uniform_valuation_bound_of_is_algebraic (s _ (by omega)) (exists_uniform_valuation_bound_of_is_algebraic (s _ (by omega)) (exists_uniform_valuation_bound_of_is_algebraic h h)))
  exact (Nat.factorial_le_pow _).trans ((exists_uniform_valuation_bound_of_is_algebraic p p).trans (mono (by omega) le_rfl))

theorem power_series_map_of_derivations (k c : ℕ) (l : k + n + 1 ≤ m) : (2 ^ ·)^[k] ((2 ^ ·)^[n] (a + c) + c) ≤ (2 ^ ·)^[m] (a + c) := by
  refine le_trans ?_ (mono l le_rfl)
  rw [add_assoc, Function.iterate_add_apply, Function.iterate_succ_apply']
  exact mono le_rfl ((Nat.add_le_add_left ((Nat.le_add_left c a).trans (le n _)) _).trans (exists_rescaled_parameter_bounds _))

theorem ad (j m n : ℕ) : ack j m + n ≤ ack j (m + n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (ack_strictMono_right j (Nat.lt_succ_self _)))

theorem ack_four_one : ack 4 1 = 65533 := by
  rw [show ack 4 1 = ack 3 (ack 3 1) from (ack_succ_succ 3 0).trans (congrArg (ack 3) (ack_succ_zero 3)), ack_three, ack_three]
  norm_num

theorem le_one_sub_inv_mul (m n : ℕ) : (2 ^ ·)^[n] (ack 4 m) ≤ ack 4 (m + n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have e : ack 4 (m + (n + 1)) = 2 ^ (ack 4 (m + n) + 3) - 3 := (ack_succ_succ 3 _).trans (ack_three _)
    have := Nat.two_pow_pos (ack 4 (m + n))
    rw [Function.iterate_succ_apply', e, pow_add]
    exact (Nat.pow_le_pow_right two_pos ih).trans (by omega)

theorem iterate_two_pow_le_ack (r : ℕ) (h : a + n + 4 ≤ r + 65533) : (2 ^ ·)^[n] (a + 65536) ≤ ack 5 (r + 1) := by
  have s := ad 4 1 (a + 3)
  have t := ad 5 0 r
  rw [ack_succ_zero 4, ack_four_one, zero_add] at t
  rw [ack_four_one] at s
  rw [ack_succ_succ 4]
  exact (mono le_rfl (le_trans (by omega) s)).trans ((le_one_sub_inv_mul _ n).trans (ack_mono_right 4 (le_trans (by omega) t)))

theorem exists_auxiliary_scale (h : n ≤ 1980) (p : 0 < a) : (2 ^ ·)^[n] (a + 65536) ≤ ack 5 a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact iterate_two_pow_le_ack r (by omega)

theorem prime_power_modulus_comparison (j R : ℕ) : ack j (ack j (ack j R)) ≤ ack (j + 1) (R + 3) := by
  rw [ack_succ_succ j (R + 2), ack_succ_succ j (R + 1), ack_succ_succ j R]
  exact ack_mono_right j (ack_mono_right j (ack_mono_right j (lt_ack_right _ R).le))

theorem log_height_ratio_le {j : ℕ} (h : n ≤ 1980) (l : 5 ≤ j) (p : 2 ≤ a) : (2 ^ ·)^[n] (ack j ((2 ^ ·)^[n] (a + 65536)) + 65536) ≤ ack (j + 1) a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' p
  rw [ack_succ_succ j (r + 1), ack_succ_succ j r]
  exact (exists_auxiliary_scale h (ack_pos _ _)).trans (ack_le_ack l (ack_mono_right j ((iterate_two_pow_le_ack r (by omega)).trans ((ack_mono_left _ l).trans (ack_succ_right_le_ack_succ_left j r)))))

end CanonicalHeights_1.P.NaturalArithmetic_2
