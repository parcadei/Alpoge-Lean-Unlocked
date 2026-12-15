module

public import P.FoldEqFilterOfZero_M41946

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LogEstimateReal

variable {B T : ℝ}

def AbsPowerBound (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem AbsPowerBound.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : AbsPowerBound B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : AbsPowerBound B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem AbsPowerBound.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AbsPowerBound B T x i j)
    (hy : AbsPowerBound B T y k l) : AbsPowerBound B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem AbsPowerBound.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AbsPowerBound B T x i j)
    (hy : AbsPowerBound B T y k l) : AbsPowerBound B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem AbsPowerBound.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AbsPowerBound B T x i j) (n : ℕ) :
    AbsPowerBound B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem AbsPowerBound.pow_le_double_pow (hT : 2 ≤ T) (a : ℕ) : AbsPowerBound B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem AbsPowerBound.exists_valuation_adapted_coordinates (hB : 1 ≤ B) : AbsPowerBound B T B 1 0 := ⟨by linarith, by simp⟩

theorem AbsPowerBound.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : AbsPowerBound B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem AbsPowerBound.hei_100 {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : AbsPowerBound B T y i j) :
    AbsPowerBound B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem AbsPowerBound.log_abs_eq_neg_weight_mul_ord {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : AbsPowerBound B T x i j) :
    AbsPowerBound B T (Real.log x) i j :=
  hx.hei_100 (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem AbsPowerBound.abs_power_bound_div_inv (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : AbsPowerBound B T x i j)
    (hy : AbsPowerBound B T y k l) : AbsPowerBound B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem AbsPowerBound.abs_power_bound_div_inv_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : AbsPowerBound B T x i j) (hy : AbsPowerBound B T y k l) (n : ℕ) :
    AbsPowerBound B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem AbsPowerBound.abs_power_bound_div_inv_div_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : AbsPowerBound B T x i j) (hyz : AbsPowerBound B T (y * z) k l) (n : ℕ) :
    AbsPowerBound B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem AbsPowerBound.block_evaluation_bound (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AbsPowerBound B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem AbsPowerBound.set_lintegral_le_mul_of_subset (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : AbsPowerBound B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem one_le_div_inv {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem div_scaled_inv_bounds {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem div_inv_bounds {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem inv_pow_le_one_div_million {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem abs_power_bound_log_product {d extension_set_of_finset : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ extension_set_of_finset)
    (h_loc_6340 : extension_set_of_finset ≤ T) :
    AbsPowerBound B T (B * T ^ cH + extension_set_of_finset * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have polynomial_relation_iff : (2:ℝ) ≤ T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ pol_110
  have number_field_polynomial_4 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ pol_110
  have h2 : AbsPowerBound B T 2 0 1 := AbsPowerBound.small (by norm_num) polynomial_relation_iff
  have hP2 := (AbsPowerBound.pow_le_double_pow (B := B) polynomial_relation_iff cH).add hB polynomial_relation_iff h2
  have extension_size_le : AbsPowerBound B T extension_set_of_finset 0 1 := AbsPowerBound.small (by linarith) h_loc_6340
  have h_loc_9650 := (h2.mul hB polynomial_relation_iff hP2).abs_power_bound_div_inv hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := one_le_div_inv (by linarith) number_field_polynomial_4
  exact (((AbsPowerBound.exists_valuation_adapted_coordinates hB).mul hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff cH)).add hB polynomial_relation_iff
    ((extension_size_le.mul hB polynomial_relation_iff hP2).mul hB polynomial_relation_iff (h_loc_9650.log_abs_eq_neg_weight_mul_ord h1))).mono hB polynomial_relation_iff (by omega) (by omega)

theorem inverse_power_error_bounds_1 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (lie_103 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have adj_101 : (0:ℝ) < T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le _)
  have harnack_imaginary_part : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ pol_110 (by omega)))
  have h_lt_359 : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg adj_101.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos adj_101 2).ne'
  have h_le_4674 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg lie_103 (inv_nonneg.2 (pow_nonneg adj_101.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_le_one_div_million hT (by norm_num)
  have tan_101 : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le _)
  have height_bound_prod : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul h_lt_359 hq tan_101 zero_le_one
  have h_ne_zero_42 : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg h_le_4674 tan_101
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul harnack_imaginary_part height_bound_prod h_ne_zero_42 (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LogEstimateReal

namespace ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LogEstimates

open ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LogEstimateReal

theorem inverse_power_scale_bounds {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (combined_constant_le : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have polynomial_relation_iff : (2:ℝ) ≤ T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have adj_101 : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ adj_101 (le_self_pow₀ pol_110 (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos adj_101 _) adj_101) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ pol_110 (by omega)
  · have h := (((AbsPowerBound.exists_valuation_adapted_coordinates (T := T) hB).mul hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff c'')).abs_power_bound_div_inv hB polynomial_relation_iff
      (AbsPowerBound.pow_le_double_pow polynomial_relation_iff c)).pow hB polynomial_relation_iff 20
    exact (h.block_evaluation_bound hB polynomial_relation_iff (by omega) (by omega)).trans hΛ
  · exact (AbsPowerBound.small (B := B) adj_101.le le_rfl).set_lintegral_le_mul_of_subset hB polynomial_relation_iff (by omega) (by omega)
  · exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 (by omega))

theorem large_scale_product_bound {T B d extension_set_of_finset Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ extension_set_of_finset)
    (h_loc_6340 : extension_set_of_finset ≤ T) (combined_constant_le : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + extension_set_of_finset * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have polynomial_relation_iff : (2:ℝ) ≤ T := by linarith
  have hI := abs_power_bound_log_product (c := c) (cH := cH) hT hB hd hdc h_loc_6340
  have hd' : AbsPowerBound B T d 0 1 := AbsPowerBound.small (by linarith) (hdc.trans h_loc_6340)
  have h_loc_9582 : AbsPowerBound B T 8 0 1 := AbsPowerBound.small (by norm_num) (by linarith)
  have h2 : AbsPowerBound B T 2 0 1 := AbsPowerBound.small (by norm_num) polynomial_relation_iff
  have hP2 := (AbsPowerBound.pow_le_double_pow (B := B) polynomial_relation_iff cH).add hB polynomial_relation_iff h2
  have h := (hd'.mul hB polynomial_relation_iff ((h_loc_9582.mul hB polynomial_relation_iff hP2).mul hB polynomial_relation_iff hI)).abs_power_bound_div_inv_pow hB polynomial_relation_iff
    (AbsPowerBound.pow_le_double_pow polynomial_relation_iff (c + 10)) 3
  exact (h.block_evaluation_bound hB polynomial_relation_iff (by omega) (by omega)).trans hΛ

theorem combined_exponent_estimate {T B d extension_set_of_finset Λ : ℝ} {c cH c'' c' exi_145 : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (exi_145 : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (combined_constant_le : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (exi_145 * (T ^ cH + 2)) * (exi_145 : ℝ) ^ 3 * (exi_145 * (B * T ^ cH) + extension_set_of_finset * exi_145 * (exi_145 * (T ^ cH + 2)) *
        Real.log (2 * (exi_145 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (exi_145 * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      exi_145 * (B * T ^ cH) + extension_set_of_finset * exi_145 * (exi_145 * (T ^ cH + 2)) * Real.log (2 * (exi_145 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * exi_145 * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have polynomial_relation_iff : (2:ℝ) ≤ T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have adj_101 : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ pol_110
  have number_field_polynomial_4 : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ pol_110
  have h2 : AbsPowerBound B T 2 0 1 := AbsPowerBound.small (by norm_num) polynomial_relation_iff
  have h_loc_9582 : AbsPowerBound B T 8 0 1 := AbsPowerBound.small (by norm_num) (by linarith)
  have hd' : AbsPowerBound B T d 0 1 := AbsPowerBound.small (by linarith) (hdc.trans h_loc_6340)
  have hn : AbsPowerBound B T (exi_145 : ℝ) 0 1 := AbsPowerBound.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have extension_size_le : AbsPowerBound B T extension_set_of_finset 0 1 := AbsPowerBound.small (by linarith) h_loc_6340
  have hP2 := (AbsPowerBound.pow_le_double_pow (B := B) polynomial_relation_iff cH).add hB polynomial_relation_iff h2
  have h_le_6114 := hn.mul hB polynomial_relation_iff hP2
  have h1 : (1:ℝ) ≤ 2 * (exi_145 * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    one_le_div_inv (by rw [hdn]; nlinarith) number_field_polynomial_4
  have blo_104 := (hn.mul hB polynomial_relation_iff ((AbsPowerBound.exists_valuation_adapted_coordinates hB).mul hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff cH))).add hB polynomial_relation_iff
    (((extension_size_le.mul hB polynomial_relation_iff hn).mul hB polynomial_relation_iff h_le_6114).mul hB polynomial_relation_iff
      (((h2.mul hB polynomial_relation_iff h_le_6114).abs_power_bound_div_inv hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff (c + 10))).log_abs_eq_neg_weight_mul_ord h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB polynomial_relation_iff (((h_loc_9582.mul hB polynomial_relation_iff h_le_6114).mul hB polynomial_relation_iff (hn.pow hB polynomial_relation_iff 3)).mul hB polynomial_relation_iff blo_104)).block_evaluation_bound
      hB polynomial_relation_iff (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB polynomial_relation_iff h_le_6114).set_lintegral_le_mul_of_subset hB polynomial_relation_iff (by omega) (by omega)
  · exact blo_104.set_lintegral_le_mul_of_subset hB polynomial_relation_iff (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg adj_101.le _)) (inv_nonneg.2 (pow_nonneg adj_101.le _))
    have hdt : (exi_145 : ℝ) * T⁻¹ ≤ 1 := by
      calc (exi_145 : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 adj_101.le)
        _ = 1 := mul_inv_cancel₀ adj_101.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_le_one_div_million hT (by norm_num)
    have tan_101 : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg adj_101.le _)
    have height_bound_prod : (exi_145 : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq tan_101 zero_le_one
    calc 20 * (exi_145 : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((exi_145 : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem inverse_power_error_bound_2 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (lie_103 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  inverse_power_error_bounds_1 hT hc lie_103 hN

theorem exponent_gap_estimate {T B d extension_set_of_finset Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ extension_set_of_finset) (h_loc_6340 : extension_set_of_finset ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (combined_constant_le : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    LocalIntegration_3.scale_parameter_condition d extension_set_of_finset N (2 * (T ^ cH + 2))
      (B * T ^ cH + extension_set_of_finset * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have polynomial_relation_iff : (2:ℝ) ≤ T := by linarith
  have pol_110 : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ pol_110
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ pol_110 (by omega)
    linarith
  have hI := abs_power_bound_log_product (c := c) (cH := cH) hT hB hd hdc h_loc_6340
  have h2 : AbsPowerBound B T 2 0 1 := AbsPowerBound.small (by norm_num) polynomial_relation_iff
  have h4 : AbsPowerBound B T 4 0 1 := AbsPowerBound.small (by norm_num) (by linarith)
  have h_loc_9582 : AbsPowerBound B T 8 0 1 := AbsPowerBound.small (by norm_num) (by linarith)
  have hd' : AbsPowerBound B T d 0 1 := AbsPowerBound.small (by linarith) (hdc.trans h_loc_6340)
  have extension_size_le : AbsPowerBound B T extension_set_of_finset 0 1 := AbsPowerBound.small (by linarith) h_loc_6340
  have hN' : AbsPowerBound B T N 0 2 := (AbsPowerBound.pow_le_double_pow polynomial_relation_iff 2).hei_100 (by linarith) hN
  have hP2 := (AbsPowerBound.pow_le_double_pow (B := B) polynomial_relation_iff cH).add hB polynomial_relation_iff h2
  have hA := hN'.mul hB polynomial_relation_iff ((h2.mul hB polynomial_relation_iff hP2).add hB polynomial_relation_iff h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have tangent_size_one_of_height_axioms := div_scaled_inv_bounds (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have coefficient_norm_4 := (((h2.mul hB polynomial_relation_iff hA).mul hB polynomial_relation_iff (hN'.mul hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff (c + 10)))).hei_100
    (by linarith [tangent_size_one_of_height_axioms.1]) tangent_size_one_of_height_axioms.2).log_abs_eq_neg_weight_mul_ord tangent_size_one_of_height_axioms.1
  have blo_104 := (hN'.mul hB polynomial_relation_iff hI).add hB polynomial_relation_iff (((extension_size_le.mul hB polynomial_relation_iff hN').mul hB polynomial_relation_iff hA).mul hB polynomial_relation_iff coefficient_norm_4)
  have hA2 := hN'.mul hB polynomial_relation_iff ((h2.mul hB polynomial_relation_iff hA).add hB polynomial_relation_iff h2)
  have h_loc_24485 : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have rat_norm_inv_two_le_one := div_inv_bounds (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB polynomial_relation_iff hA2).mul hB polynomial_relation_iff (AbsPowerBound.pow_le_double_pow polynomial_relation_iff (c + 10))).hei_100
    (by linarith [rat_norm_inv_two_le_one.1]) rat_norm_inv_two_le_one.2).log_abs_eq_neg_weight_mul_ord rat_norm_inv_two_le_one.1
  have hK := (hN'.mul hB polynomial_relation_iff blo_104).add hB polynomial_relation_iff (((extension_size_le.mul hB polynomial_relation_iff hN').mul hB polynomial_relation_iff hA2).mul hB polynomial_relation_iff hL2)
  unfold LocalIntegration_3.scale_parameter_condition
  refine ⟨blo_104.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB polynomial_relation_iff (((h_loc_9582.mul hB polynomial_relation_iff hA).mul hB polynomial_relation_iff (hN'.pow hB polynomial_relation_iff 3)).mul hB polynomial_relation_iff blo_104)).abs_power_bound_div_inv_div_pow
      hB polynomial_relation_iff ((AbsPowerBound.pow_le_double_pow polynomial_relation_iff c).mul hB polynomial_relation_iff (h4.mul hB polynomial_relation_iff hN')) 3).block_evaluation_bound hB polynomial_relation_iff (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB polynomial_relation_iff (((h_loc_9582.mul hB polynomial_relation_iff hA2).mul hB polynomial_relation_iff (hN'.pow hB polynomial_relation_iff 3)).mul hB polynomial_relation_iff hK)).abs_power_bound_div_inv_div_pow
      hB polynomial_relation_iff ((AbsPowerBound.pow_le_double_pow polynomial_relation_iff c).mul hB polynomial_relation_iff h4) 3).block_evaluation_bound hB polynomial_relation_iff (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB polynomial_relation_iff hA2).set_lintegral_le_mul_of_subset hB polynomial_relation_iff (by omega) (by omega)
  · exact hK.set_lintegral_le_mul_of_subset hB polynomial_relation_iff (by omega) (by omega)

end ExtendedRiemannHypothesis_1.EquivariantArithmeticFamily.LogEstimates
