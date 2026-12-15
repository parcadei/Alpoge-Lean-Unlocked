import P.PairingAndFueterPolyaErrorBounds_M09089

noncomputable section
namespace w_arith.E.ConstantFamily_1
namespace LogExp

def prime_power_coordinate_2 (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def exponential_growth_index_1 (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * prime_power_coordinate_2 b k + 2 * b)
def exponential_growth_index (b n k : ℕ) : ℕ := (3 ^ (25 + b) * prime_power_coordinate_2 b k ^ (b + 2)) ^ (8 * n ^ 2)
def log_growth_bound_1 (b n k : ℕ) : ℕ := 7 * n * exponential_growth_index b n k * b * prime_power_coordinate_2 b k ^ 3 * exponential_growth_index_1 b n k ^ 2

theorem computable_growth_estimate (b n k : ℕ) :
    comparisonConstant_1 b n k = 100 * b * n * prime_power_coordinate_2 b k ^ 3 * exponential_growth_index_1 b n k * log_growth_bound_1 b n k ^ (2 * b) + 100 := rfl

theorem cast_prime_power_coordinate (b k : ℕ) : (prime_power_coordinate_2 b k : ℝ) =
    100 * ((b:ℝ) + 1) * ((k:ℝ) * ((10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) * k + 1)) := by
  unfold prime_power_coordinate_2; push_cast; ring

theorem cast_log_exponent (b n k : ℕ) : (exponential_growth_index_1 b n k : ℝ) = 4 * n * (5 + ((b:ℝ) + 2) * (prime_power_coordinate_2 b k : ℝ) + 2 * b) := by
  unfold exponential_growth_index_1; push_cast; ring

theorem cast_exponential_growth_index (b n k : ℕ) : (exponential_growth_index b n k : ℝ) = ((3:ℝ) ^ (25 + b) * (prime_power_coordinate_2 b k : ℝ) ^ (b + 2)) ^ (8 * n ^ 2) := by
  unfold exponential_growth_index; push_cast; ring

theorem cast_log_growth_bound (b n k : ℕ) : (log_growth_bound_1 b n k : ℝ) =
    7 * n * (exponential_growth_index b n k : ℝ) * b * (prime_power_coordinate_2 b k : ℝ) ^ 3 * (exponential_growth_index_1 b n k : ℝ) ^ 2 := by
  unfold log_growth_bound_1; push_cast; ring

theorem cast_comparison_constant (b n k : ℕ) : (comparisonConstant_1 b n k : ℝ) =
    100 * b * n * (prime_power_coordinate_2 b k : ℝ) ^ 3 * (exponential_growth_index_1 b n k : ℝ) * (log_growth_bound_1 b n k : ℝ) ^ (2 * b) + 100 := by
  rw [computable_growth_estimate]; push_cast; ring

theorem regroup_square_power_product (E e Y P Q : ℝ) (b : ℕ) :
    E ^ 2 * Y ^ (2 * b) * (e ^ 2 * (P ^ b * Q ^ b * Q ^ b)) = (E * e) ^ 2 * (Y ^ 2 * P * Q ^ 2) ^ b := by
  ring

theorem mul_triple_product_pow (Y P Q R : ℝ) (b : ℕ) : (Y * (P * Q * R)) ^ b = Y ^ b * (P ^ b * Q ^ b * R ^ b) := by
  simp only [mul_pow]

theorem one_le_coordinate_mul_packing_bound (hC : prime_measure_condition_2) {b k : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) : 1 ≤ (prime_power_coordinate_2 b k : ℝ) * packing_coefficient_bound_1 b k := by
  have h_mem_1178 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h_loc_23798 : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hc0, hc1⟩ := hC.1 b hb
  have hE := cast_prime_power_coordinate b k
  have h_loc_1940 : 0 < (prime_power_coordinate_2 b k : ℝ) := by rw [hE]; positivity
  generalize h_mem_990 : (10 ^ 4 * (b:ℝ) ^ 2 * (2 * (b:ℝ)) ^ b) = C at hc1 hE
  have analytic_geometry : 0 ≤ C := hc0.trans hc1
  have matrix_comparison_of_local_data : (0:ℝ) ≤ k := by linarith
  have hK1 : 1 ≤ (k:ℝ) * (C * k + 1) := by nlinarith [mul_nonneg (mul_nonneg analytic_geometry matrix_comparison_of_local_data) matrix_comparison_of_local_data]
  have h1 : 100 * ((b:ℝ) + 1) ≤ prime_power_coordinate_2 b k := by rw [hE]; exact le_mul_of_one_le_right (by positivity) hK1
  have h2 : (k:ℝ) * (pairing_bound_1 b * k + 1) ≤ prime_power_coordinate_2 b k := by
    rw [hE]
    calc (k:ℝ) * (pairing_bound_1 b * k + 1) ≤ k * (C * k + 1) := by gcongr
      _ ≤ 100 * ((b:ℝ) + 1) * (k * (C * k + 1)) := le_mul_of_one_le_left (by linarith) (by linarith)
  have hpos : 0 < (k:ℝ) * (pairing_bound_1 b * k + 1) :=
    mul_pos (by linarith) (by nlinarith [mul_nonneg hc0 matrix_comparison_of_local_data])
  have heq : packing_coefficient_bound_1 b k = min 1 (min (1 / (100 * ((b:ℝ) + 1))) ((1 / (k:ℝ)) / (pairing_bound_1 b * k + 1))) := rfl
  have stable_subspace_of_commuting_span : 1 / (prime_power_coordinate_2 b k : ℝ) ≤ packing_coefficient_bound_1 b k := by
    rw [heq]
    refine le_min ?_ (le_min ?_ ?_)
    · rw [div_le_iff₀ h_loc_1940]; linarith
    · exact one_div_le_one_div_of_le (by positivity) h1
    · rw [div_div]; exact one_div_le_one_div_of_le hpos h2
  rw [div_le_iff₀ h_loc_1940] at stable_subspace_of_commuting_span; linarith

theorem pairing_error_exponential_bounds {b n : ℕ} {e E : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (he1 : e ≤ 1)
    (h_loc_18923 : 1 ≤ E * e) :
    20 ≤ pairing_error_bound b n e ∧ pairing_error_bound b n e ≤ 4 * n * (5 + ((b:ℝ) + 2) * E + 2 * b) ∧
      Real.exp (pairing_error_bound b n e ^ 2 / 2) ≤ ((3:ℝ) ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) := by
  have h_mem_1178 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h_le_2829 : 1 / e ≤ E := by rw [div_le_iff₀ he0]; linarith
  have h_loc_7060 : 1 ≤ 1 / e := by rw [le_div_iff₀ he0]; linarith
  have exh_100 : Real.log (1 / e) ≤ E := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 / e); linarith
  have hle_124 : 0 ≤ Real.log (1 / e) := Real.log_nonneg h_loc_7060
  have h_le_2791 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3); linarith
  have h_le_4553 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hA : pairing_error_bound b n e = 4 * n * max 5 (Real.sqrt (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) := rfl
  have h_loc_6165 : Real.exp (25 + (((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3)) ≤
      (3:ℝ) ^ (25 + b) * E ^ (b + 2) := by
    have h1 : Real.exp 25 ≤ (3:ℝ) ^ 25 := by
      have : Real.exp 25 = Real.exp 1 ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 25
    have h2 : Real.exp (((b:ℝ) + 2) * Real.log (1 / e)) = (1 / e) ^ (b + 2) := by
      rw [show ((b:ℝ) + 2) = ((b + 2 : ℕ) : ℝ) by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    have h3 : Real.exp ((b:ℝ) * Real.log 3) = (3:ℝ) ^ b := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [Real.exp_add, Real.exp_add, h2, h3, pow_add (3:ℝ) 25 b]
    calc Real.exp 25 * ((1 / e) ^ (b + 2) * 3 ^ b) ≤ 3 ^ 25 * (E ^ (b + 2) * 3 ^ b) := by gcongr
      _ = 3 ^ 25 * 3 ^ b * E ^ (b + 2) := by ring
  generalize h_loc_21703 : ((b:ℝ) + 2) * Real.log (1 / e) + b * Real.log 3 = L at hA h_loc_6165
  have h_lt_325 : 0 ≤ L := by
    rw [← h_loc_21703]; exact add_nonneg (mul_nonneg (by positivity) hle_124) (mul_nonneg (by positivity) h_le_4553)
  have h_le_5738 : L ≤ ((b:ℝ) + 2) * E + 2 * b := by
    have h1 := mul_le_mul_of_nonneg_left exh_100 (by positivity : (0:ℝ) ≤ (b:ℝ) + 2)
    have h2 := mul_le_mul_of_nonneg_left h_le_2791 (by positivity : (0:ℝ) ≤ (b:ℝ))
    rw [← h_loc_21703]; linarith
  have hsq : Real.sqrt L ≤ 1 + L := by
    calc Real.sqrt L ≤ Real.sqrt ((1 + L) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 + L := Real.sqrt_sq (by linarith)
  have h_loc_9908 : (5:ℝ) ≤ max 5 (Real.sqrt L) := le_max_left _ _
  have hm : max 5 (Real.sqrt L) ≤ 5 + L := max_le (by linarith) (by linarith)
  have par_101 : (max 5 (Real.sqrt L)) ^ 2 ≤ 25 + L := by
    rcases le_total 5 (Real.sqrt L) with h | h
    · rw [max_eq_right h, Real.sq_sqrt h_lt_325]; linarith
    · rw [max_eq_left h]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA]; nlinarith
  · rw [hA]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hA2 : pairing_error_bound b n e ^ 2 / 2 ≤ ((8 * n ^ 2 : ℕ) : ℝ) * (25 + L) := by
      rw [hA]; push_cast
      have : (4 * (n:ℝ) * max 5 (Real.sqrt L)) ^ 2 / 2 = 8 * (n:ℝ) ^ 2 * (max 5 (Real.sqrt L)) ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left par_101 (by positivity)
    calc Real.exp (pairing_error_bound b n e ^ 2 / 2) ≤ Real.exp (((8 * n ^ 2 : ℕ) : ℝ) * (25 + L)) := Real.exp_le_exp.mpr hA2
      _ = Real.exp (25 + L) ^ (8 * n ^ 2) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h_loc_6165 _

theorem gaussian_pairing_error_estimate {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_loc_18923 : 1 ≤ E * e)
    (h_le_2700 : 20 ≤ pairing_error_bound b n e) (h_arg_4174 : pairing_error_bound b n e ≤ Ab) (h_mem_1333 : 1 ≤ H * Real.exp (-(pairing_error_bound b n e) ^ 2 / 2)) :
    1 ≤ (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ b * fueter_polya_error_1 b n e := by
  have h_mem_1178 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [fueter_polya_error_1, shift_profile_2, approximation_error]
  generalize h_loc_20630 : pairing_error_bound b n e = A at h_le_2700 h_arg_4174 h_mem_1333 ⊢
  generalize h_loc_15986 : Real.exp (-A ^ 2 / 2) = Z at h_mem_1333 ⊢
  have h_ne_zero_861 : 0 < A := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have analytic_polynomial_condition_of_special_linear : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have form_nonneg_of_mem : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have key : 7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2 := by
    field_simp
    try ring
  calc (1:ℝ) ≤ (7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 3 * (Ab / A) ^ 2) ^ b := by
        apply one_le_pow₀
        refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ?_ h_mem_1333) (one_le_pow₀ h_loc_18923)) (one_le_pow₀ ?_)
        · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
        · rw [le_div_iff₀ h_ne_zero_861]; linarith
    _ = (7 * n * H * b * E ^ 3 * Ab ^ 2 * (Z / (2 * Real.pi * n) * (e * (e / A)) * (e / A / b))) ^ b := by
        rw [key]
    _ = _ := mul_triple_product_pow _ _ _ _ b

theorem pairing_error_comparison {b n : ℕ} {e E Ab H : ℝ} (hb : 1 ≤ b) (hn : 1 ≤ n) (he0 : 0 < e) (h_loc_18923 : 1 ≤ E * e)
    (hE : 1 ≤ E) (hH : 1 ≤ H)
    (h_le_2700 : 20 ≤ pairing_error_bound b n e) (h_arg_4174 : pairing_error_bound b n e ≤ Ab) (h_mem_1333 : 1 ≤ H * Real.exp (-(pairing_error_bound b n e) ^ 2 / 2)) :
    (b * n : ℝ) / (e ^ 2 * (shift_profile_2 b n e * (e * approximation_error b n e) ^ b)) ≤
      b * n * E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) := by
  have h_mem_1178 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  simp only [shift_profile_2, approximation_error]
  generalize h_loc_20630 : pairing_error_bound b n e = A at h_le_2700 h_arg_4174 h_mem_1333 ⊢
  generalize h_loc_15986 : Real.exp (-A ^ 2 / 2) = Z at h_mem_1333 ⊢
  have h_diff : 0 < Z := by rw [← h_loc_15986]; exact Real.exp_pos _
  have h_ne_zero_861 : 0 < A := by linarith
  have h_le_8037 : 1 ≤ Ab := by linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have analytic_polynomial_condition_of_special_linear : (b:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have form_nonneg_of_mem : (n:ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hD : 0 < e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b) := by
    have : (0:ℝ) < n := by linarith
    positivity
  have key : E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b))
      = (E * e) ^ 2 * ((7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2) ^ b :=
    regroup_square_power_product _ _ _ _ _ b
  have grading_compatibility_of_conjugation : (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ 2 * (Z / (2 * Real.pi * n)) * (e * (e / A)) ^ 2
      = 7 / (2 * Real.pi) * (H * Z) * (E * e) ^ 4 * (Ab / A) ^ 2 * (7 * n * H * b ^ 2 * E ^ 2 * Ab ^ 2) := by
    field_simp
    try ring
  have h1 : 1 ≤ E ^ 2 * (7 * n * H * b * E ^ 3 * Ab ^ 2) ^ (2 * b) *
      (e ^ 2 * ((Z / (2 * Real.pi * n)) ^ b * (e * (e / A)) ^ b * (e * (e / A)) ^ b)) := by
    rw [key, grading_compatibility_of_conjugation]
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_loc_18923) (one_le_pow₀ ?_)
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ?_ h_mem_1333) (one_le_pow₀ h_loc_18923)) (one_le_pow₀ ?_)) ?_
    · rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d2]
    · rw [le_div_iff₀ h_ne_zero_861]; linarith
    · refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH)
        (one_le_pow₀ h_mem_1178)) (one_le_pow₀ hE)) (one_le_pow₀ h_le_8037)
  rw [div_le_iff₀ hD]
  have admissible_forms_criterion : (0:ℝ) ≤ b * n := by positivity
  have := mul_le_mul_of_nonneg_left h1 admissible_forms_criterion
  linarith

end LogExp

set_option maxHeartbeats 1000000 in
open LogExp in
theorem local_measure_bound_holds : local_measure_bound_2 := by
  intro hC b n k hb hn hk
  have h_mem_1178 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨he0, he1, -, -⟩ := hC.2 b k hk
  have h_loc_18923 := one_le_coordinate_mul_packing_bound hC hb hk
  generalize h_le_943 : (prime_power_coordinate_2 b k : ℝ) = E at h_loc_18923
  have h_loc_1940 : (0:ℝ) ≤ E := by rw [← h_le_943]; positivity
  have hE : 1 ≤ E := by nlinarith [mul_nonneg h_loc_1940 (sub_nonneg.2 he1)]
  obtain ⟨h_le_2700, h_arg_4174, h_ne_zero_374⟩ := pairing_error_exponential_bounds hb hn he0 he1 h_loc_18923
  have h_loc_13937 := cast_log_exponent b n k
  have h_loc_1738 := cast_exponential_growth_index b n k
  have h_exists_169 := cast_log_growth_bound b n k
  have hF := cast_comparison_constant b n k
  rw [h_le_943] at h_loc_13937 h_loc_1738 h_exists_169 hF
  rw [← h_loc_13937] at h_arg_4174
  rw [← h_loc_1738] at h_ne_zero_374
  generalize (exponential_growth_index_1 b n k : ℝ) = Ab at h_arg_4174 h_loc_13937 h_exists_169 hF
  generalize (exponential_growth_index b n k : ℝ) = H at h_ne_zero_374 h_loc_1738 h_exists_169
  generalize (log_growth_bound_1 b n k : ℝ) = Y at h_exists_169 hF
  generalize (comparisonConstant_1 b n k : ℝ) = F at hF ⊢
  generalize he : packing_coefficient_bound_1 b k = e at *
  have h_ne_zero_861 : 0 < pairing_error_bound b n e := by linarith
  have h_le_8037 : 1 ≤ Ab := by linarith
  have hX1 : 1 ≤ Real.exp (pairing_error_bound b n e ^ 2 / 2) := Real.one_le_exp (by positivity)
  have hH : 1 ≤ H := hX1.trans h_ne_zero_374
  have h_mem_1333 : 1 ≤ H * Real.exp (-(pairing_error_bound b n e) ^ 2 / 2) := by
    have h0 : Real.exp (pairing_error_bound b n e ^ 2 / 2) * Real.exp (-(pairing_error_bound b n e) ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show pairing_error_bound b n e ^ 2 / 2 + -(pairing_error_bound b n e) ^ 2 / 2 = 0 by ring, Real.exp_zero]
    rw [← h0]; exact mul_le_mul_of_nonneg_right h_ne_zero_374 (Real.exp_pos _).le
  have wed_100 := gaussian_pairing_error_estimate hb hn he0 h_loc_18923 h_le_2700 h_arg_4174 h_mem_1333
  have hx := pairing_error_comparison hb hn he0 h_loc_18923 hE hH h_le_2700 h_arg_4174 h_mem_1333
  rw [← h_exists_169] at wed_100 hx
  have hY : 1 ≤ Y := by
    rw [h_exists_169]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hnR) hH) h_mem_1178)
      (one_le_pow₀ hE)) (one_le_pow₀ h_le_8037)
  have h_le_854 : 1 ≤ Y ^ b := one_le_pow₀ hY
  have h_le_2499 : 1 ≤ Y ^ (2 * b) := one_le_pow₀ hY
  have admissible_forms_criterion : 1 ≤ (b:ℝ) * n := one_le_mul_of_one_le_of_one_le h_mem_1178 hnR
  have double_block_equiv_1 : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have specialize_rename_eq_aeval : 1 ≤ E ^ 3 := one_le_pow₀ hE
  set M := (b:ℝ) * n * E ^ 3 * Ab * Y ^ (2 * b) with hM
  have hF' : F = 100 * M + 100 := by rw [hF, hM]; ring
  have first_period_eq : Ab ≤ M := by
    have : M = Ab * ((b * n) * E ^ 3 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le admissible_forms_criterion specialize_rename_eq_aeval) h_le_2499)
  have hM1 : Ab * E ≤ M := by
    have : M = Ab * E * ((b * n) * E ^ 2 * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le admissible_forms_criterion double_block_equiv_1) h_le_2499)
  have hM2 : Y ^ b ≤ M := by
    have : M = Y ^ b * ((b * n) * E ^ 3 * Ab * Y ^ b) := by rw [hM, two_mul, pow_add]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le admissible_forms_criterion specialize_rename_eq_aeval) h_le_8037) h_le_854)
  have hM3 : Ab * E ^ 3 ≤ M := by
    have : M = Ab * E ^ 3 * ((b * n) * Y ^ (2 * b)) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le admissible_forms_criterion h_le_2499)
  have h_le_5598 : (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) ≤ M := by
    have : M = (b:ℝ) * n * E ^ 2 * Y ^ (2 * b) * (E * Ab) := by rw [hM]; ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hE h_le_8037)
  have h_le_1372 : 1 ≤ Ab / pairing_error_bound b n e := by rw [le_div_iff₀ h_ne_zero_861]; linarith
  have h_loc_14326 : e / pairing_error_bound b n e ≤ 1 := by rw [div_le_iff₀ h_ne_zero_861]; linarith
  have h_loc_5653 : 0 ≤ e / pairing_error_bound b n e := by positivity
  have h_le_879 : e * (e / pairing_error_bound b n e) ≤ 1 := (mul_le_of_le_one_left h_loc_5653 he1).trans h_loc_14326
  have h_le_278 : 0 ≤ e * (e / pairing_error_bound b n e) := by positivity
  refine ⟨by linarith, ?_, by linarith, ?_, ?_⟩
  · calc (1:ℝ) ≤ (Ab / pairing_error_bound b n e) * (E * e) := one_le_mul_of_one_le_of_one_le h_le_1372 h_loc_18923
      _ = Ab * E * (e / pairing_error_bound b n e) := by ring
      _ ≤ F * (e / pairing_error_bound b n e) := mul_le_mul_of_nonneg_right (by linarith) h_loc_5653
  · have height_cons_one_le_sum : 0 ≤ fueter_polya_error_1 b n e := by nlinarith
    calc (1:ℝ) ≤ Y ^ b * fueter_polya_error_1 b n e :=   wed_100
      _ = (2 * Y ^ b) * (fueter_polya_error_1 b n e /    2) := by ring
      _ ≤ F * (fueter_polya_error_1 b n e / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  · apply max_le
    · have hs : fueter_polya_error_2 b n e = max 3 (8 / (e * (e * (e / pairing_error_bound b n e)))) := rfl
      rw [hs]
      apply max_le (by linarith)
      rw [div_le_iff₀ (by positivity)]
      have h_loc_9582 := one_le_mul_of_one_le_of_one_le h_le_1372 (one_le_pow₀ (n := 3) h_loc_18923)
      calc (8:ℝ) ≤ 8 * ((Ab / pairing_error_bound b n e) * (E * e) ^ 3) := by linarith
        _ = 8 * Ab * E ^ 3 * (e * (e * (e / pairing_error_bound b n e))) := by ring
        _ ≤ F * (e * (e * (e / pairing_error_bound b n e))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have hs : fueter_polya_error b n e = max 2 (|error_scale b n e + e * (e / pairing_error_bound b n e)| + 2) := rfl
      have hr : error_scale b n e = max (5 * approximation_error b n e)
          (Real.sqrt ((b * n : ℝ) / (e ^ 2 * (shift_profile_2 b n e * (e * approximation_error b n e) ^ b)))) := rfl
      have h_loc_19675 : (0:ℝ) ≤ b * n * E ^ 2 * Y ^ (2 * b) := by positivity
      have hsq : Real.sqrt ((b * n : ℝ) / (e ^ 2 * (shift_profile_2 b n e * (e * approximation_error b n e) ^ b))) ≤
          1 + b * n * E ^ 2 * Y ^ (2 * b) := by
        calc _ ≤ Real.sqrt ((1 + b * n * E ^ 2 * Y ^ (2 * b)) ^ 2) := Real.sqrt_le_sqrt (hx.trans (by nlinarith [h_loc_19675]))
          _ = _ := Real.sqrt_sq (by linarith)
      have h_loc_6260 : approximation_error b n e ≤ 1 := by unfold approximation_error; exact h_loc_14326
      have h_lt_505 : 0 ≤ error_scale b n e := by rw [hr]; exact le_max_of_le_right (Real.sqrt_nonneg _)
      have hρ : error_scale b n e ≤ 6 + b * n * E ^ 2 * Y ^ (2 * b) := by
        rw [hr]; exact max_le (by linarith) (by linarith)
      rw [hs]
      apply max_le (by linarith)
      rw [abs_of_nonneg (add_nonneg h_lt_505 h_le_278)]
      linarith

end w_arith.E.ConstantFamily_1
