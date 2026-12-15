module
public import P.LocalComponentLifting_M51577

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.LogarithmicEstimates

def exists_polynomial_gl_curve_of_nilpotent (c : ℕ) : ℕ := 10 ^ 6 * (c + 1) ^ 2

theorem one_le_exp_bound (c : ℕ) : 1 ≤ exists_polynomial_gl_curve_of_nilpotent c := by
  unfold exists_polynomial_gl_curve_of_nilpotent; nlinarith [Nat.zero_le c]

theorem le_exponential_bound (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1) ^ 2) : m ≤ exists_polynomial_gl_curve_of_nilpotent c :=
  hm.trans (Nat.mul_le_mul_right _ hA)

theorem le_polynomial_exponential_bound (c : ℕ) {m A : ℕ} (hA : A ≤ 10 ^ 6) (hm : m ≤ A * (c + 1)) : m ≤ exists_polynomial_gl_curve_of_nilpotent c :=
  le_exponential_bound c hA (hm.trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.le_mul_self _)))

theorem hundred_mul_sq_le_ninth_pow {T : ℝ} (hT : 2 ≤ T) : 100 * T ^ 2 ≤ T ^ 9 := by
  have h7 : (100 : ℝ) ≤ T ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 7)
  calc 100 * T ^ 2 ≤ T ^ 7 * T ^ 2 := by gcongr
    _ = T ^ 9 := by ring

theorem positive_and_scaled_bounds {T : ℝ} (hT : 2 ≤ T) (K : ℕ) : (100 * T ^ 2) ^ K ≤ T ^ (9 * K) := by
  rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (hundred_mul_sq_le_ninth_pow hT) K

theorem pow_le_pow_of_mul_le {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) {m k l : ℕ} (hyx : y ≤ x ^ m) (h : m * k ≤ l) :
    y ^ k ≤ x ^ l :=
  (pow_le_pow_left₀ hy hyx k).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hx h)

theorem double_mul_pow_le_pow {x : ℝ} (hx : 2 ≤ x) {m k : ℕ} (h : m + 1 ≤ k) : 2 * x ^ m ≤ x ^ k := by
  calc 2 * x ^ m ≤ x * x ^ m := by gcongr
    _ = x ^ (m + 1) := by ring
    _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) h

structure Data_1 (c : ℕ) (T lam lo hi S : ℝ) : Prop where
  two_le : 2 ≤ T
  pow_le : T ^ exists_polynomial_gl_curve_of_nilpotent c ≤ lam
  scaled_lambda_lt_lower : 0.96 * lam < lo
  lo_lt_hi : lo < hi
  hi_lt : hi < 1.09 * lam
  bounded_basis_of_large_gap : lam ≤ Real.exp T
  scale : S = (100 * T ^ 2) ^ (c + 1)

namespace Data_1

variable {c : ℕ} {T lam lo hi S : ℝ} (h : Data_1 c T lam lo hi S)
include h

theorem one_le_ultrascale_threshold : 1 ≤ T := by linarith [h.two_le]

theorem parameter_le_lambda : T ≤ lam := by
  have := pow_le_pow_right₀ h.one_le_ultrascale_threshold (one_le_exp_bound c)
  rw [pow_one] at this
  exact this.trans h.pow_le

theorem two_le_lam : 2 ≤ lam := h.two_le.trans h.parameter_le_lambda

theorem lo_pos_and_le : 0 < lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_lam]

theorem one_le_lower_scale : 1 ≤ lo := by linarith [h.scaled_lambda_lt_lower, h.two_le_lam]

theorem one_le_hi : 1 ≤ hi := by linarith [h.one_le_lower_scale, h.lo_lt_hi]

theorem upper_le_twice_lambda : hi ≤ 2 * lam := by linarith [h.hi_lt, h.two_le_lam]

theorem upper_le_lambda_sq : hi ≤ lam ^ 2 := by nlinarith [h.upper_le_twice_lambda, h.two_le_lam]

theorem upper_lt_twice_lower : hi < 2 * lo := by linarith [h.hi_lt, h.scaled_lambda_lt_lower, h.two_le_lam]

theorem generated_subring_le_iff : S ≤ T ^ (9 * (c + 1)) := h.scale ▸ positive_and_scaled_bounds h.two_le _

theorem square_scale_le : 100 * T ^ 2 ≤ S := by
  rw [h.scale]; exact le_self_pow₀ (by nlinarith [h.two_le]) (by omega)

theorem one_le_s : 1 ≤ S := by nlinarith [h.square_scale_le, h.two_le]

theorem parameter_le_scale_1 : T ≤ S := by nlinarith [h.square_scale_le, h.two_le]

theorem scale_le_lambda_pow : S ≤ lam ^ (9 * (c + 1)) :=
  h.generated_subring_le_iff.trans (pow_le_pow_left₀ (by linarith [h.two_le]) h.parameter_le_lambda _)

theorem upper_mul_scale_le_pow : hi * S ≤ lam ^ (9 * (c + 1) + 2) := by
  rw [pow_add, mul_comm]
  exact mul_le_mul h.scale_le_lambda_pow h.upper_le_lambda_sq (by linarith [h.one_le_hi]) (pow_nonneg (by linarith [h.two_le_lam]) _)

theorem one_le_upper_scale : 1 ≤ hi * S := by nlinarith [h.one_le_hi, h.one_le_s]

theorem lambda_le_polynomial_power : lam ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c :=
  le_self_pow₀ (by linarith [h.two_le_lam]) (by have := one_le_exp_bound c; omega)

theorem local_parameter_pow : ((hi * S) ^ 50) ^ 1000 ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c := by
  rw [← pow_mul]
  exact pow_le_pow_of_mul_le (by linarith [h.two_le_lam]) (by linarith [h.one_le_upper_scale]) h.upper_mul_scale_le_pow
    (le_exponential_bound c (A := 550000) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem pow_le_scaled_pow : S ^ 50 ≤ (hi * S) ^ 50 :=
  pow_le_pow_left₀ (by linarith [h.one_le_s]) (by nlinarith [h.one_le_hi, h.one_le_s]) 50

theorem scale_pow_le_polynomial_power : S ^ c ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c :=
  pow_le_pow_of_mul_le h.one_le_ultrascale_threshold (by linarith [h.one_le_s]) h.generated_subring_le_iff (le_exponential_bound c (A := 9) (by norm_num) (by nlinarith [Nat.zero_le c]))

theorem moment_bound_le_exp_neg : (S * hi / lo) ^ c ≤ lo := by
  have h1 : S * hi / lo ≤ 2 * S := by
    rw [div_le_iff₀ h.lo_pos_and_le]
    nlinarith [mul_le_mul_of_nonneg_left h.upper_lt_twice_lower.le (by linarith [h.one_le_s] : (0 : ℝ) ≤ S)]
  have h_mem_894 : (0 : ℝ) ≤ T ^ (9 * (c + 1)) := pow_nonneg (by linarith [h.two_le]) _
  have h2 : 2 * S ≤ T ^ (9 * (c + 1) + 1) := by
    rw [pow_succ]; nlinarith [h.generated_subring_le_iff, h.two_le]
  have h0 : 0 ≤ S * hi / lo :=
    div_nonneg (mul_nonneg (by linarith [h.one_le_s]) (by linarith [h.one_le_hi])) h.lo_pos_and_le.le
  have h3 : (S * hi / lo) ^ c ≤ T ^ ((9 * (c + 1) + 1) * c) :=
    pow_le_pow_of_mul_le h.one_le_ultrascale_threshold h0 (h1.trans h2) le_rfl
  have h4 : 2 * T ^ ((9 * (c + 1) + 1) * c) ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c :=
    double_mul_pow_le_pow h.two_le (le_exponential_bound c (A := 10) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith [h.scaled_lambda_lt_lower, h.pow_le, h.two_le_lam]

theorem two_mul_pow_le_scale_pow : 2 * (hi * S) ^ c ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c := by
  have h1 : (hi * S) ^ c ≤ lam ^ ((9 * (c + 1) + 2) * c) :=
    pow_le_pow_of_mul_le (by linarith [h.two_le_lam]) (by linarith [h.one_le_upper_scale]) h.upper_mul_scale_le_pow le_rfl
  have h2 : 2 * lam ^ ((9 * (c + 1) + 2) * c) ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c :=
    double_mul_pow_le_pow h.two_le_lam (le_exponential_bound c (A := 11) (by norm_num) (by nlinarith [Nat.zero_le c]))
  linarith

theorem scale_product_pow_le : (hi * S) ^ c ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c := by
  have := h.two_mul_pow_le_scale_pow
  have : 0 ≤ (hi * S) ^ c := pow_nonneg (by linarith [h.one_le_upper_scale]) c
  linarith

theorem four_mul_pow_le_lambda_pow : 4 * S ^ 20 ≤ lam ^ exists_polynomial_gl_curve_of_nilpotent c := by
  have h1 : S ^ 20 ≤ T ^ (9 * (c + 1) * 20) :=
    pow_le_pow_of_mul_le h.one_le_ultrascale_threshold (by linarith [h.one_le_s]) h.generated_subring_le_iff le_rfl
  have h4 : (4 : ℝ) ≤ T ^ 2 := by nlinarith [h.two_le]
  have h2 : 4 * S ^ 20 ≤ T ^ (9 * (c + 1) * 20 + 2) := by
    rw [pow_add, mul_comm]
    exact mul_le_mul h1 h4 (by norm_num) (pow_nonneg (by linarith [h.two_le]) _)
  have h3 : T ^ (9 * (c + 1) * 20 + 2) ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c :=
    pow_le_pow_right₀ h.one_le_ultrascale_threshold (le_polynomial_exponential_bound c (A := 182) (by norm_num) (by omega))
  linarith [h.pow_le, h.lambda_le_polynomial_power]

theorem weighted_sum_le_of_margin : S ^ 3 + 1 ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c := by
  have h1 : S ^ 3 ≤ T ^ (9 * (c + 1) * 3) :=
    pow_le_pow_of_mul_le h.one_le_ultrascale_threshold (by linarith [h.one_le_s]) h.generated_subring_le_iff le_rfl
  have h0 : 1 ≤ S ^ 3 := one_le_pow₀ h.one_le_s
  have h2 : 2 * T ^ (9 * (c + 1) * 3) ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c :=
    double_mul_pow_le_pow h.two_le (le_polynomial_exponential_bound c (A := 28) (by norm_num) (by omega))
  linarith

theorem scaled_square_pow_le : (100 * T ^ 2) ^ c ≤ S := by
  rw [h.scale]; exact pow_le_pow_right₀ (by nlinarith [h.two_le]) (by omega)

theorem prime_parameter_growth_bound : hi * (100 * T ^ 2) ^ c + S ^ 30 ≤ lam * T ^ exists_polynomial_gl_curve_of_nilpotent c := by
  have h1 : S ^ 30 ≤ T ^ (9 * (c + 1) * 30) :=
    pow_le_pow_of_mul_le h.one_le_ultrascale_threshold (by linarith [h.one_le_s]) h.generated_subring_le_iff le_rfl
  have h2 : 2 * T ^ (9 * (c + 1) * 30) ≤ T ^ exists_polynomial_gl_curve_of_nilpotent c :=
    double_mul_pow_le_pow h.two_le (le_polynomial_exponential_bound c (A := 271) (by norm_num) (by omega))
  have h_loc_23704 : S ≤ S ^ 30 := le_self_pow₀ h.one_le_s (by norm_num)
  have hS0 : 0 ≤ S ^ 30 := by positivity
  have a1 : hi * (100 * T ^ 2) ^ c ≤ hi * S ^ 30 :=
    mul_le_mul_of_nonneg_left (h.scaled_square_pow_le.trans h_loc_23704) (by linarith [h.one_le_hi])
  have a2 : hi * S ^ 30 ≤ 1.09 * lam * S ^ 30 := mul_le_mul_of_nonneg_right h.hi_lt.le hS0
  have a3 : lam * (2 * S ^ 30) ≤ lam * T ^ exists_polynomial_gl_curve_of_nilpotent c :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.two_le_lam])
  nlinarith [h.two_le_lam]

theorem scaled_quadratic_pow_le : hi * (100 * T ^ 2) ^ c ≤ (hi * S) ^ 50 :=
  (mul_le_mul_of_nonneg_left h.scaled_square_pow_le (by linarith [h.one_le_hi])).trans
    (le_self_pow₀ h.one_le_upper_scale (by norm_num))

theorem log_lambda_le : Real.log lam ≤ T :=
  (Real.log_le_iff_le_exp (by linarith [h.two_le_lam])).2 h.bounded_basis_of_large_gap

theorem contains_special_linear_growth : 10 ^ 5 ≤ T := by
  have h2 : (2 : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent c ≤ lam := (pow_le_pow_left₀ (by norm_num) h.two_le _).trans h.pow_le
  have h3 : (exists_polynomial_gl_curve_of_nilpotent c : ℝ) * Real.log 2 ≤ Real.log lam := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have h4 : (10 : ℝ) ^ 6 ≤ exists_polynomial_gl_curve_of_nilpotent c := by
    have : 10 ^ 6 ≤ exists_polynomial_gl_curve_of_nilpotent c := le_exponential_bound c le_rfl (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have h5 := Real.log_two_gt_d9
  have abv_100 : (10 : ℝ) ^ 6 * 0.6931471803 ≤ (exists_polynomial_gl_curve_of_nilpotent c : ℝ) * Real.log 2 :=
    mul_le_mul h4 h5.le (by norm_num) (by positivity)
  linarith [h.log_lambda_le]

theorem log_scaled_pow_le : Real.log ((hi * S) ^ 50) ≤ S := by
  have continuous_matrix_eq_2 := h.contains_special_linear_growth
  have hS := h.square_scale_le
  rw [Real.log_pow, Real.log_mul (by linarith [h.one_le_hi]) (by linarith [h.one_le_s])]
  have h1 : Real.log hi ≤ 1 + T := by
    have e : Real.log hi ≤ Real.log (2 * lam) := Real.log_le_log (by linarith [h.one_le_hi]) h.upper_le_twice_lambda
    rw [Real.log_mul (by norm_num) (by linarith [h.two_le_lam])] at e
    linarith [h.log_lambda_le, Real.log_two_lt_d9]
  have hSp : 0 < S := by linarith [h.one_le_s]
  have h2 : Real.log S ≤ 2 * Real.sqrt S := by
    have e := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hSp)
    rw [Real.log_sqrt hSp.le] at e
    linarith
  have h3 : (200 : ℝ) ≤ Real.sqrt S := by
    rw [Real.le_sqrt (by norm_num) hSp.le]; nlinarith
  have h4 : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSp.le
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (Real.sqrt_nonneg S), mul_nonneg (sub_nonneg.2 continuous_matrix_eq_2) (by linarith : (0 : ℝ) ≤ T)]

theorem valuation_derivation_change_le : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) + 1 / S ≤ 1 / (4 * T) := by
  have continuous_matrix_eq_2 := h.contains_special_linear_growth
  have hS := h.square_scale_le
  have adj_101 : 0 < T := by linarith
  have a : 1 / S ≤ (100 * T ^ 2)⁻¹ := by rw [one_div]; exact inv_anti₀ (by positivity) hS
  have b : Real.sqrt ((100 * T ^ 2)⁻¹ + 1 / S) ≤ 1 / (5 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have e : (1 / (5 * T)) ^ 2 = 4 * (100 * T ^ 2)⁻¹ := by field_simp; ring
    rw [e]
    have : (0 : ℝ) ≤ (100 * T ^ 2)⁻¹ := by positivity
    linarith
  have c' : 1 / S ≤ 1 / (20 * T) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e : 1 / (5 * T) + 1 / (20 * T) = 1 / (4 * T) := by field_simp; ring
  linarith

theorem lex_product_le : 4 * int_to_lex_product (2 * (T ^ 4)⁻¹) T ≤ 1 / (2 * T) := by
  have continuous_matrix_eq_2 := h.contains_special_linear_growth
  have adj_101 : 0 < T := by linarith
  unfold int_to_lex_product
  have r : (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ 2 * (T ^ 3)⁻¹ := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have e1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 := by
      calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have e2 : ((T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) = (T ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast T 4, ← Real.rpow_mul adj_101.le]
      norm_num
    rw [e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have k : Real.sqrt (3 * (2 * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + 2 * (T ^ 4)⁻¹ * T) ≤ 1 / (8 * T) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have spe_100 : 2 * (T ^ 4)⁻¹ * T = 2 * (T ^ 3)⁻¹ := by field_simp
    have finite_prime_condition_of_max_valuation_diff : (1 / (8 * T)) ^ 2 = 8 * (T ^ 3)⁻¹ * (T / 512) := by field_simp; ring
    rw [spe_100, finite_prime_condition_of_max_valuation_diff]
    have abv_100 : (1 : ℝ) ≤ T / 512 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have h7 : (0 : ℝ) ≤ (T ^ 3)⁻¹ := by positivity
    nlinarith
  have e : 4 * (1 / (8 * T)) = 1 / (2 * T) := by field_simp; ring
  linarith

theorem weierstrass_bound_of_root_heights : local_component_lifting S ≤ (T ^ 4)⁻¹ := by
  unfold local_component_lifting
  rw [inv_pow]
  have adj_101 : 0 < T := by linarith [h.two_le]
  refine inv_anti₀ (by positivity) ?_
  calc T ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ adj_101.le h.parameter_le_scale_1 4
    _ ≤ S ^ 20 := pow_le_pow_right₀ h.one_le_s (by norm_num)

theorem inv_fourth_pow_le_quarter : (T ^ 4)⁻¹ ≤ 1 / 4 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  have := pow_le_pow_left₀ (by norm_num) h.two_le 4
  linarith

theorem inv_pow_le_inv_scale_pow : (T ^ exists_polynomial_gl_curve_of_nilpotent c)⁻¹ ≤ (S ^ c)⁻¹ :=
  inv_anti₀ (pow_pos (by linarith [h.one_le_s]) c) h.scale_pow_le_polynomial_power

end Data_1

end com_125.LogarithmicEstimates
