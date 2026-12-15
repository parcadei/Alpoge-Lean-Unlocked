import P.FiniteRelationWitnesses_M99403

set_option autoImplicit false

namespace SmoothHypersurfaces_1.EffectiveForm_1
namespace padic_field_derivation

theorem translated_subobject_le {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : k ≤ (2 * r) ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem one_le_real_pow {r : ℕ} (hr : 1 ≤ r) (k : ℕ) : 1 ≤ (2 * r) ^ k := Nat.one_le_pow _ _ (by omega)

theorem mono {H : ℝ} (hH : 1 ≤ H) {a b : ℕ} (h : a ≤ b) : (2 * H) ^ a ≤ (2 * H) ^ b :=
  pow_le_pow_right₀ (by linarith) h

theorem effective_bound_of_prime_power_window {H : ℝ} (hH : 1 ≤ H) (a : ℕ) : (2 : ℝ) ^ a ≤ (2 * H) ^ a :=
  pow_le_pow_left₀ (by norm_num) (by linarith) a

theorem comp {c c' r r' k : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) (h : r' ≤ k * r) :
    norm_sq_mul_pow_le_sum_of_squares c r' (norm_sq_mul_pow_le_sum_of_squares c' r H) ≤ norm_sq_mul_pow_le_sum_of_squares (c * (k + 1) + c' + 1) r H := by
  unfold norm_sq_mul_pow_le_sum_of_squares
  have h1 : 2 * (2 * H) ^ (2 * r) ^ c' ≤ (2 * H) ^ (2 * r) ^ (c' + 1) := by
    have a1 : (2 * r) ^ c' + 1 ≤ (2 * r) ^ (c' + 1) := by
      have := one_le_real_pow hr c'
      rw [pow_succ]
      nlinarith
    refine le_trans ?_ (mono hH a1)
    rw [pow_succ]
    have : (0 : ℝ) < (2 * H) ^ (2 * r) ^ c' := by positivity
    nlinarith
  have h2 : (2 * r') ^ c ≤ (2 * r) ^ (c * (k + 1)) := by
    rw [mul_comm c, pow_mul]
    refine Nat.pow_le_pow_left ?_ c
    have := translated_subobject_le hr k
    rw [pow_succ]
    calc 2 * r' ≤ 2 * (k * r) := Nat.mul_le_mul_left 2 h
      _ = k * (2 * r) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  calc (2 * (2 * H) ^ (2 * r) ^ c') ^ (2 * r') ^ c ≤ ((2 * H) ^ (2 * r) ^ (c' + 1)) ^ (2 * r') ^ c :=
        pow_le_pow_left₀ (by positivity) h1 _
    _ = (2 * H) ^ ((2 * r) ^ (c' + 1) * (2 * r') ^ c) := (pow_mul _ _ _).symm
    _ ≤ _ := by
        refine mono hH ?_
        calc (2 * r) ^ (c' + 1) * (2 * r') ^ c ≤ (2 * r) ^ (c' + 1) * (2 * r) ^ (c * (k + 1)) :=
              Nat.mul_le_mul_left _ h2
          _ = _ := by rw [← pow_add]; congr 1; ring

theorem factorial_mem_prime_of_log_norm_bound {r r' k : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) (h : r' ≤ k * r) :
    (r'.factorial : ℝ) ≤ norm_sq_mul_pow_le_sum_of_squares (2 * k + 2) r H := by
  unfold norm_sq_mul_pow_le_sum_of_squares
  have h1 : r' ≤ (2 * r) ^ (k + 1) := by
    have := translated_subobject_le hr k
    rw [pow_succ]
    calc r' ≤ k * r := h
      _ ≤ k * (2 * r) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have h2 : r' * r' ≤ (2 * r) ^ (2 * k + 2) := by
    calc r' * r' ≤ (2 * r) ^ (k + 1) * (2 * r) ^ (k + 1) := Nat.mul_le_mul h1 h1
      _ = _ := by rw [← pow_add]; congr 1; ring
  have h3 : r'.factorial ≤ 2 ^ (r' * r') := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow r').trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := r')).le _)
  have h4 : (r'.factorial : ℝ) ≤ (2 : ℝ) ^ (r' * r') := by exact_mod_cast h3
  exact h4.trans ((effective_bound_of_prime_power_window hH _).trans (mono hH h2))

theorem ex {c r : ℕ} {H : ℝ} (hr : 1 ≤ r) (hH : 1 ≤ H) :
    Real.exp ((2 * r) ^ c * (1 + Real.log H)) ≤ norm_sq_mul_pow_le_sum_of_squares (c + 1) r H := by
  unfold norm_sq_mul_pow_le_sum_of_squares
  have e1 : ((2 : ℝ) * r) ^ c = (((2 * r) ^ c : ℕ) : ℝ) := by push_cast; rfl
  rw [e1, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), pow_succ', pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h3 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  refine le_trans ?_ (mono hH (a := 2) (by omega))
  nlinarith

theorem eta_100 {c r : ℕ} {H : ℝ} (hH : 1 ≤ H) :
    r * Real.log (norm_sq_mul_pow_le_sum_of_squares c r H) ≤ (2 * r) ^ (c + 1) * (1 + Real.log H) := by
  unfold norm_sq_mul_pow_le_sum_of_squares
  rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith), pow_succ]
  push_cast
  have h1 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2 : 0 ≤ Real.log H := Real.log_nonneg hH
  have h3 : (0 : ℝ) ≤ (2 * (r : ℝ)) ^ c * r := by positivity
  calc (r : ℝ) * ((2 * (r : ℝ)) ^ c * (Real.log 2 + Real.log H))
      = ((2 * (r : ℝ)) ^ c * r) * (Real.log 2 + Real.log H) := by ring
    _ ≤ ((2 * (r : ℝ)) ^ c * r) * (2 * (1 + Real.log H)) := mul_le_mul_of_nonneg_left (by linarith) h3
    _ = _ := by ring

end padic_field_derivation

open padic_field_derivation in
theorem dedekind_field_condition_valid : dedekind_domain_arithmetic_condition_2 := by
  intro c c' r r' k H H' hr hH
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun h => ⟨comp hr hH h, factorial_mem_prime_of_log_norm_bound hr hH h⟩, ex hr hH, eta_100 hH⟩
  · unfold norm_sq_mul_pow_le_sum_of_squares
    refine le_trans ?_ (mono hH (one_le_real_pow hr c))
    rw [pow_one]
    linarith
  · unfold norm_sq_mul_pow_le_sum_of_squares
    have h1 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact h1.trans ((effective_bound_of_prime_power_window hH k).trans (mono hH (translated_subobject_le hr k)))
  · intro hc hr' h_le_7456
    unfold norm_sq_mul_pow_le_sum_of_squares
    have h1 : (2 * r) ^ c ≤ (2 * r') ^ c' :=
      (Nat.pow_le_pow_right (by omega) hc).trans (Nat.pow_le_pow_left (by omega) _)
    exact (mono hH h1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · unfold norm_sq_mul_pow_le_sum_of_squares
    rw [← pow_add]
    refine mono hH ?_
    have h1 : (2 * r) ^ c ≤ (2 * r) ^ (c + c') := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 * r) ^ c' ≤ (2 * r) ^ (c + c') := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (2 * r) ^ (c + c') * 2 ≤ (2 * r) ^ (c + c') * (2 * r) := Nat.mul_le_mul_left _ (by omega)
    rw [pow_succ]
    omega
  · unfold norm_sq_mul_pow_le_sum_of_squares
    rw [← pow_mul]
    refine mono hH ?_
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (translated_subobject_le hr k)
  · unfold norm_sq_mul_pow_le_sum_of_squares
    rw [← pow_mul]
    refine mono hH ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)

end SmoothHypersurfaces_1.EffectiveForm_1
