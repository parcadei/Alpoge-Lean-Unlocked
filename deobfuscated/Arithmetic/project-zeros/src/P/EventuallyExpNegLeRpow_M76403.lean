module

public import P.DivScaleLeError_M64267
public import P.LocalComponentLifting_M51577

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting

open com_125

theorem eventually_exp_neg_le_rpow {T c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hc : 0 < c) : Real.exp (5000 * c) ≤ T ^ c := by
  have adj_101 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [Real.rpow_def_of_pos adj_101]
  apply Real.exp_le_exp.mpr
  have hlo_156 : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log T := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith

theorem approximation_error_le_inv_sq {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (h_le_4907 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 2 * (T ^ 2)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ pol_110))
  have h_loc_6344 : e / T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have h_loc_487 : τ ≤ (T ^ 20)⁻¹ := by
    have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_loc_6344 (by norm_num)
    have h2 : e / T ≤ e := div_le_self he0 pol_110
    linarith
  have h_le_6587 : (T ^ 20)⁻¹ ≤ (T ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  set π := 2 * (T ^ 10)⁻¹ + 2 * τ with hπ
  have uniformizer_ne_zero_1 : 0 ≤ π := by positivity
  have h_le_1082 : π ≤ 4 * (T ^ 10)⁻¹ := by linarith
  have hx : (0 : ℝ) < (T ^ 2)⁻¹ := by positivity
  have hx1 : (T ^ 2)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hA : π ≤ ((T ^ 2)⁻¹) ^ 4 := by
    have : 4 * (T ^ 10)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 10)⁻¹ = (T ^ 10 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
      rw [this, show 2 * 4 = 8 by norm_num]
      have h_loc_9582 : 0 < T ^ 8 := by positivity
      have h2 : 4 ≤ T ^ 2 := by nlinarith
      nlinarith
    linarith
  have hB : π * T ≤ ((T ^ 2)⁻¹) ^ 2 := by
    have h1 : π * T ≤ 4 * (T ^ 10)⁻¹ * T := mul_le_mul_of_nonneg_right h_le_1082 adj_101.le
    have h2 : 4 * (T ^ 10)⁻¹ * T = 4 * (T ^ 9)⁻¹ := by field_simp
    have h3 : 4 * (T ^ 9)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 9)⁻¹ = (T ^ 9 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 9 = T ^ 5 * T ^ 4 := by ring
      rw [this]
      have h5 : 4 ≤ T ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 5)
      have h4 : 0 < T ^ 4 := by positivity
      nlinarith
    linarith
  have h := ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.ModularDensity.bin_entropy_add_le_sq_1 uniformizer_ne_zero_1 hx hx1 hA hB
  unfold exists_uniform_approximation_exponent
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  exact Real.sqrt_le_sqrt h

theorem lex_product_le_inverse_sq {T τ' S : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ') (hτ' : τ' ≤ (T ^ 9)⁻¹) (hS0 : 0 ≤ S)
    (hS : S ≤ T ^ 2) : int_to_lex_product τ' S ≤ 2 * (T ^ 2)⁻¹ := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have mul_vec_mem_kernel : 0 < (T ^ 9)⁻¹ := by positivity
  have hi1 : (T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h1 : τ' ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ' (by norm_num)
  have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge mul_vec_mem_kernel hi1 (by norm_num)
  have h3 : ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) ≤ (T ^ 4)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 4)⁻¹)]
    apply Real.sqrt_le_sqrt
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have h4 : τ' * S ≤ (T ^ 4)⁻¹ := by
    have h5 : τ' * S ≤ (T ^ 9)⁻¹ * T ^ 2 := mul_le_mul hτ' hS hS0 mul_vec_mem_kernel.le
    have abv_100 : (T ^ 9)⁻¹ * T ^ 2 = (T ^ 7)⁻¹ := by field_simp
    have h7 : (T ^ 7)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
    linarith
  unfold int_to_lex_product
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  apply Real.sqrt_le_sqrt
  have h_loc_9582 : (2 * (T ^ 2)⁻¹) ^ 2 = 4 * (T ^ 4)⁻¹ := by field_simp; ring
  rw [h_loc_9582]
  linarith

theorem exists_positive_scale_threshold {T e τ τ' S d : ℝ} {M : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ T ^ (-20 : ℝ)) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ (e / T) ^ 4) (hM : (M : ℝ) ≤ T ^ (1 / 1000 : ℝ))
    (h0 : 0 ≤ τ') (hτ' : τ' ≤ M * (T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ M * T ^ (1 / 1000 : ℝ)) :
    d + M * (50 * e + 20 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * τ) T) + T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M +
        8 * int_to_lex_product τ' S ≤ d + T ^ (-((1 / 3 : ℝ) ^ 2)) * Real.sqrt M := by
  have h_loc_22210 : (100 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have h_loc_14165 : (2 : ℝ) ≤ T ^ (2 / 9 : ℝ) := by
    refine le_trans ?_ (eventually_exp_neg_le_rpow hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (2 / 9 : ℝ))]
  have h_loc_12168 : (212 : ℝ) ≤ T ^ (8 / 9 : ℝ) := by
    refine le_trans ?_ (eventually_exp_neg_le_rpow hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (8 / 9 : ℝ))]
  clear hT
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  rcases Nat.eq_zero_or_pos M with first_period_eq | first_period_eq
  · subst first_period_eq
    have h_le_6719 : τ' = 0 := by simp at hτ'; linarith
    have h_le_8644 : S = 0 := by simp at hS; linarith
    subst h_le_6719 h_le_8644
    simp [int_to_lex_product]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast first_period_eq
  have h_loc_11725 : (M : ℝ) ≤ T := by
    refine hM.trans ?_
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = T := Real.rpow_one T
  have lie_bracket_eq_zero_of_ne : e ≤ (T ^ 20)⁻¹ := by
    rw [Real.rpow_neg adj_101.le] at he
    exact_mod_cast he
  have hf := approximation_error_le_inv_sq h_loc_22210 he0 lie_bracket_eq_zero_of_ne h_le_4907 hτ
  have h_le_6587 : (T ^ 20)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ pol_110 (by norm_num))
  have hδ : (M : ℝ) * (50 * e + 20 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ 90 * T⁻¹ := by
    have h1 : 50 * e + 20 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 90 * (T ^ 2)⁻¹ := by linarith
    have h2 : (M : ℝ) * (50 * e + 20 * exists_uniform_approximation_exponent (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ T * (90 * (T ^ 2)⁻¹) :=
      mul_le_mul h_loc_11725 h1 (by unfold exists_uniform_approximation_exponent; positivity) adj_101.le
    have h3 : T * (90 * (T ^ 2)⁻¹) = 90 * T⁻¹ := by field_simp
    linarith
  have h_le_3668 : τ' ≤ (T ^ 9)⁻¹ := by
    have h1 : (M : ℝ) * (T ^ 10)⁻¹ ≤ T * (T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right h_loc_11725 (by positivity)
    have h2 : T * (T ^ 10)⁻¹ = (T ^ 9)⁻¹ := by field_simp
    linarith
  have hS2 : S ≤ T ^ 2 := by
    have h1 : T ^ (1 / 1000 : ℝ) ≤ T := by
      calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = T := Real.rpow_one T
    have h2 : (M : ℝ) * T ^ (1 / 1000 : ℝ) ≤ T * T := mul_le_mul h_loc_11725 h1 (by positivity) adj_101.le
    nlinarith
  have hκ := lex_product_le_inverse_sq h_loc_22210 h0 h_le_3668 hS0 hS2
  have hκ' : 8 * int_to_lex_product τ' S ≤ 16 * T⁻¹ := by
    have h1 : (T ^ 2)⁻¹ ≤ T⁻¹ := inv_anti₀ adj_101 (by nlinarith)
    linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM1
  set a := T ^ (-((1 / 3 : ℝ) ^ 2)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos adj_101 _
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a * (T ^ (2 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101]
    norm_num
  have h_loc_24037 : T⁻¹ = a * (T ^ (8 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg adj_101.le, ← Real.rpow_add adj_101, ← Real.rpow_neg_one]
    norm_num
  have h_loc_1791 : (T ^ (2 / 9 : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_14165
  have h_loc_4644 : (T ^ (8 / 9 : ℝ))⁻¹ ≤ 1 / 212 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_12168
  have hA : T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M ≤ a / 2 * Real.sqrt M := by
    rw [h13]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left h_loc_1791 ha0.le
    linarith
  have hB : 106 * T⁻¹ ≤ a / 2 * Real.sqrt M := by
    rw [h_loc_24037]
    have h1 := mul_le_mul_of_nonneg_left h_loc_4644 ha0.le
    have h2 : a / 2 ≤ a / 2 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
    nlinarith
  have hsum : a / 2 * Real.sqrt M + a / 2 * Real.sqrt M = a * Real.sqrt M := by ring
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularCounting
