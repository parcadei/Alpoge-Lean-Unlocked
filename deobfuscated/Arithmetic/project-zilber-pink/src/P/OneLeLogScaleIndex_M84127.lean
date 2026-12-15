module
public import Mathlib

@[expose] public section

noncomputable section
namespace com_125
namespace ProjectiveKobayashiChain

theorem affine_error_le {B d d' h_arg_3449 h_le_3002 h_arg_7300 ex : ℝ} (hB : B ≤ d * (h_arg_3449 + h_le_3002) + ex) (hQ : 2 * h_arg_3449 ≤ h_arg_7300)
    (hd' : 0 ≤ d') : B + h_arg_3449 * (2 * d' - d) ≤ d' * h_arg_7300 + d * h_le_3002 + ex := by
  nlinarith [mul_le_mul_of_nonneg_left hQ hd']

def log_scale_index_2 (b q : ℕ) (j : ℕ) : ℕ := (fun x => Nat.sqrt x * b)^[j] q

theorem log_scale_index_zero (b q : ℕ) : log_scale_index_2 b q 0 = q := rfl

theorem log_scale_index_succ (b q j : ℕ) : log_scale_index_2 b q (j + 1) = Nat.sqrt (log_scale_index_2 b q j) * b := by
  unfold log_scale_index_2
  rw [Function.iterate_succ_apply']

theorem one_le_log_scale_index {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) : 1 ≤ log_scale_index_2 b q j := by
  induction j with
  | zero => simpa [log_scale_index_zero] using hq
  | succ j ih =>
    rw [log_scale_index_succ]
    have : 1 ≤ Nat.sqrt (log_scale_index_2 b q j) := Nat.le_sqrt.mpr (by simpa using ih)
    nlinarith

theorem twice_log_nat_sqrt_le (x : ℕ) : 2 * Real.log (Nat.sqrt x) ≤ Real.log x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hs1 : 1 ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by omega)
  have hs0 : (0 : ℝ) < Nat.sqrt x := by exact_mod_cast hs1
  have hsq : ((Nat.sqrt x : ℝ)) ^ 2 ≤ x := by exact_mod_cast Nat.sqrt_le' x
  calc 2 * Real.log (Nat.sqrt x) = Real.log ((Nat.sqrt x : ℝ) ^ 2) := by
        rw [Real.log_pow]; push_cast; ring
    _ ≤ Real.log x := Real.log_le_log (by positivity) hsq

theorem log_scale_step_le_half {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (log_scale_index_2 b q (j + 1)) - 2 * Real.log b ≤ (Real.log (log_scale_index_2 b q j) - 2 * Real.log b) / 2 := by
  rw [log_scale_index_succ]
  have hx1 : 1 ≤ log_scale_index_2 b q j := one_le_log_scale_index hb hq j
  have hs1 : 1 ≤ Nat.sqrt (log_scale_index_2 b q j) := Nat.le_sqrt.mpr (by simpa using hx1)
  have hs0 : (0 : ℝ) < Nat.sqrt (log_scale_index_2 b q j) := by exact_mod_cast hs1
  have analytic_polynomial_condition_of_special_linear : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 := twice_log_nat_sqrt_le (log_scale_index_2 b q j)
  push_cast
  rw [Real.log_mul hs0.ne' analytic_polynomial_condition_of_special_linear.ne']
  linarith

theorem log_scale_le_div_pow {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (j : ℕ) :
    Real.log (log_scale_index_2 b q j) - 2 * Real.log b ≤ (Real.log q - 2 * Real.log b) / 2 ^ j := by
  induction j with
  | zero => simp [log_scale_index_zero]
  | succ j ih =>
    calc Real.log (log_scale_index_2 b q (j + 1)) - 2 * Real.log b
        ≤ (Real.log (log_scale_index_2 b q j) - 2 * Real.log b) / 2 := log_scale_step_le_half hb hq j
      _ ≤ ((Real.log q - 2 * Real.log b) / 2 ^ j) / 2 := by linarith
      _ = (Real.log q - 2 * Real.log b) / 2 ^ (j + 1) := by rw [pow_succ]; field_simp

theorem log_scale_index_lt_fourth_pow {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) : log_scale_index_2 b q N < b ^ 4 := by
  have hle := log_scale_le_div_pow hb hq N
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : (Real.log q - 2 * Real.log b) / 2 ^ N < 2 * Real.log b := by
    rw [div_lt_iff₀ hN]; linarith
  have hlt : Real.log (log_scale_index_2 b q N) < Real.log ((b : ℝ) ^ 4) := by
    rw [Real.log_pow]; push_cast; linarith
  by_contra hc
  push_neg at hc
  have h_loc_15306 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have : Real.log ((b : ℝ) ^ 4) ≤ Real.log (log_scale_index_2 b q N) :=
    Real.log_le_log h_loc_15306 (by exact_mod_cast hc)
  linarith

theorem exists_first_scale_below_fourth_power {b q N : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b) :
    ∃ i ≤ N, log_scale_index_2 b q i < b ^ 4 ∧ ∀ j < i, b ^ 4 ≤ log_scale_index_2 b q j := by
  classical
  have hex : ∃ i, log_scale_index_2 b q i < b ^ 4 := ⟨N, log_scale_index_lt_fourth_pow hb hq h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (log_scale_index_lt_fourth_pow hb hq h), Nat.find_spec hex, fun j hj => ?_⟩
  exact not_lt.mp (Nat.find_min hex hj)

theorem next_scale_ge_cube {b q j : ℕ} (h : b ^ 4 ≤ log_scale_index_2 b q j) : b ^ 3 ≤ log_scale_index_2 b q (j + 1) := by
  rw [log_scale_index_succ]
  have : b ^ 2 ≤ Nat.sqrt (log_scale_index_2 b q j) := Nat.le_sqrt.mpr (by nlinarith [h])
  calc b ^ 3 = b ^ 2 * b := by ring
    _ ≤ Nat.sqrt (log_scale_index_2 b q   j) * b := Nat.mul_le_mul_right b this

end ProjectiveKobayashiChain
end com_125
