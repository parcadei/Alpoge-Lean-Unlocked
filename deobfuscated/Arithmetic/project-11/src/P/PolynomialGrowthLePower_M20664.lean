import P.PrimeFamilyCompatibility_M09895

namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1 ArithmeticGrowth
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2

theorem real_place_factor_eq (k s : ℕ) (hk : 1 ≤ k) :
    real_place_factor_1 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have matrix_comparison_of_local_data : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : degree_constant_3 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold degree_constant_3; field_simp
  unfold real_place_factor_1 polynomial_weight_1 poly_growth_constant
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold degree_constant_3
  push_cast
  field_simp
  ring

theorem two_le_degree_multiplier (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem degree_bound_factorization (k s : ℕ) (hk : 1 ≤ k) :
    monomial_count_bound k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold monomial_count_bound
  rw [real_place_factor_eq k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem real_place_factor_pos (k s : ℕ) (hk : 1 ≤ k) : 0 < real_place_factor_1 k s := by
  have hX2 := two_le_degree_multiplier k s hk
  have h_lt_565 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [real_place_factor_eq k s hk]
  exact one_div_pos.mpr h_lt_565

section powers
variable {a k s : ℕ}

theorem nonarchimedean_quartic_le (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem polynomial_growth_le_power (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := nonarchimedean_quartic_le k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem diagonal_degree_weight_le_pow (hk : 1 ≤ k) (hs : s ≤ a) : polynomial_weight_2 k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * degree_constant_3 k) = 4 * (k : ℝ) ^ 4 := by
    unfold degree_constant_3; field_simp; ring
  have hc : polynomial_weight_1 k s 1 * degree_constant_3 k = 20 * (k : ℝ) ^ 2 * real_place_factor_1 k s := by
    unfold real_place_factor_1; field_simp
  have q := nonarchimedean_quartic_le k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (polynomial_growth_le_power hk hs)
  unfold polynomial_weight_2
  rw [he, hc, real_place_factor_eq k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

end ExplicitBounds_1.FinitePolynomialData
