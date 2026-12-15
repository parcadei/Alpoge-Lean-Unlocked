module

public import P.WeierstrassGrowthBound_M56327
import P.ExpNatLeThreePow_M43830

@[expose] public section

namespace Corollaries_1

private lemma exp_nat_le_three_pow_1 (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  have := Real.exp_one_lt_d9
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by norm_num at this ⊢; linarith) k

private lemma step_size_bounds (A n : ℕ) : 0 < weierstrass_growth_bound_1 A n ∧
    weierstrass_growth_bound_1 A n ≤ 1 / 2 ∧
    6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) * weierstrass_growth_bound_1 A n = 1 := by
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : 0 < 6 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by positivity
  refine ⟨by rw [weierstrass_growth_bound_1]; positivity, ?_, by rw [weierstrass_growth_bound_1]; field_simp⟩
  rw [weierstrass_growth_bound_1, div_le_div_iff₀ hpos (by norm_num)]
  nlinarith [mul_nonneg h_ne_zero_861 form_nonneg_of_mem]

private lemma differential_exponent_linear_bound (A n : ℕ) :
    (1 - weierstrass_growth_bound_1 A n / (4 - weierstrass_growth_bound_1 A n)) /
      (1 - (1 - weierstrass_growth_bound_1 A n / (4 - weierstrass_growth_bound_1 A n))) ≤
      24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) := by
  obtain ⟨hη, h_le_3447, h_loc_10874⟩ := step_size_bounds A n
  generalize weierstrass_growth_bound_1 A n = η at hη h_le_3447 h_loc_10874 ⊢
  have h_lt_955 : 4 - η ≠ 0 := by linarith
  have h_loc_9441 : (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) * η = 4 - 2 * η := by
    rw [sub_sub_cancel]
    field_simp
    ring
  generalize (1 - η / (4 - η)) / (1 - (1 - η / (4 - η))) = k at h_loc_9441 ⊢
  nlinarith

private lemma inverse_parameter_quadratic_bound (A n : ℕ) :
    (1 / ((n : ℝ) + 1) / 2 * weierstrass_growth_bound_1 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ ≤
      192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_le_8529 : Real.exp 25 ≤ 3 ^ 25 := by
    have := exp_nat_le_three_pow_1 25
    rwa [Nat.cast_ofNat] at this
  have h_le_4474 : Real.exp 25 * Real.exp 25 ≤ 3 ^ 50 := by
    calc Real.exp 25 * Real.exp 25 ≤ (3 : ℝ) ^ 25 * 3 ^ 25 :=
          mul_le_mul h_le_8529 h_le_8529 (Real.exp_pos _).le (by positivity)
      _ = 3 ^ 50 := by norm_num
  have heq : (1 / ((n : ℝ) + 1) / 2 * weierstrass_growth_bound_1 A n /
      (16 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1)))⁻¹ =
      192 * (Real.exp 25 * Real.exp 25) * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := by
    rw [weierstrass_growth_bound_1]
    field_simp
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h_le_4474 (by norm_num)) (by positivity)) (by positivity)

private lemma exponential_le_differential_bound (A n : ℕ) :
    Real.exp (3 * ((A : ℝ) + 1 + 1 + ((A : ℝ) + 1) ^ 2) + 6 + 3 ^ 25 *
      (192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2) ^
        (24 * ((A : ℝ) + 1) * ((n : ℝ) + 1))) ≤ differential_order_bound A n := by
  have hK : 24 * ((A : ℝ) + 1) * ((n : ℝ) + 1) = ((24 * (A + 1) * (n + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hK, Real.rpow_natCast, differential_order_bound, Nat.cast_pow, Nat.cast_ofNat]
  convert exp_nat_le_three_pow_1 (3 * ((A + 1) + 1 + (A + 1) ^ 2) + 6 +
      3 ^ 25 * (192 * 3 ^ 50 * (A + 1) ^ 2 * (n + 1) ^ 2) ^ (24 * (A + 1) * (n + 1))) using 2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem effective_differential_estimate : curve_differential_bound := by
  intro A n G m hm hG hz h4 hA s hs
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨hη, h_le_3447, h_loc_10874⟩ := step_size_bounds A n
  have h_loc_4384 : 6 * ((A : ℝ) + 1) * weierstrass_growth_bound_1 A n ≤ 1 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_loc_3705 : (1 : ℝ) ≤ 192 * 3 ^ 50 * ((A : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (by linarith))) (one_le_pow₀ hn)
  have hbound := analytic_function_parameter_estimate (by linarith) hm hη h_le_3447 (by positivity)
    (by rw [div_le_one (by linarith)]; exact hn) h_loc_4384 h_loc_3705 (inverse_parameter_quadratic_bound A n)
    (differential_exponent_linear_bound A n) hG hz h4 (fun s h0 h12 => (hA s h0 h12).trans
      (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg s.im]))) hs
  rw [show 1 / ((n : ℝ) + 1) * m = m / ((n : ℝ) + 1) by ring] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right (exponential_le_differential_bound A n) (Real.exp_pos _).le)

end Corollaries_1
