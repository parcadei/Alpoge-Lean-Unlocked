module

public import P.NegMulErrorBound_M48366
public import P.ApproximationExponentLe_M83637
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open com_125 Ari_102.PrimeLocalAnalysis

theorem approximation_exponent_le_six_div_sq (sc : RationalUltrascale) :
    exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 6 / sc.T ^ 2 := by
  have adj_101 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_mem_894 : 0 < sc.T := by linarith
  have he := sc.ramification_index_pos
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have h_le_4907 := sc.tau_pos
  have hτ : sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
  have h_loc_6344 : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    rw [div_le_iff₀ h_mem_894]
    calc sc.e ≤ 1 / sc.T := he1
      _ = 1 / sc.T ^ 2 * sc.T := by field_simp
  have h_le_1767 : sc.τ ≤ 1 / sc.T ^ 8 := by
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := hτ
      _ ≤ (1 / sc.T ^ 2) ^ 4 := by gcongr
      _ = 1 / sc.T ^ 8 := by ring
  have h_ne_zero_1243 : (sc.T ^ 10)⁻¹ ≤ 1 / sc.T ^ 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [pow_pos h_mem_894 8, pow_le_pow_left₀ (by norm_num) adj_101 2]
  set x := 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by positivity
  have h_le_4468 : x ≤ 4 / sc.T ^ 8 := by rw [hx]; linarith [show 4 / sc.T ^ 8 = 2 * (1 / sc.T ^ 8) + 2 * (1 / sc.T ^ 8) by ring]
  have h_loc_20097 : 4 / sc.T ^ 8 ≤ 1 / sc.T ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h_mem_894 2, pow_le_pow_left₀ (by norm_num) adj_101 6, show sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 by ring]
  have hx2 : x ≤ 1 / sc.T ^ 2 := h_le_4468.trans h_loc_20097
  have h12 : x ≤ 1 / 2 := hx2.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hu : x ≤ 2 * (2 / sc.T ^ 2) ^ 4 := by
    refine h_le_4468.trans ?_
    rw [show 2 * (2 / sc.T ^ 2) ^ 4 = 32 / sc.T ^ 8 by ring]
    gcongr; norm_num
  have h_loc_6446 : x * sc.T ≤ √x := by
    have hs : √x ≤ 1 / sc.T := by
      rw [Real.sqrt_le_left (by positivity)]
      calc x ≤ 1 / sc.T ^ 2 := hx2
        _ = (1 / sc.T) ^ 2 := by ring
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, hsx]
      _ ≤ √x * 1 := by
          gcongr
          calc √x * sc.T ≤ 1 / sc.T * sc.T := by gcongr
            _ = 1 := by field_simp
      _ = √x := mul_one _
  have := approximation_exponent_le hx0 (by positivity) h12 hu h_loc_6446
  linarith [show 3 * (2 / sc.T ^ 2) = 6 / sc.T ^ 2 by ring]

theorem exists_inverse_error_scale (sc : RationalUltrascale) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) :
    ∃ y : ℝ, 0 < y ∧ 51 ≤ y ∧ y ^ 9 = sc.T ∧ sc.T ^ (1 / 1000 : ℝ) ≤ y ∧ prime_power_residue_family_condition.neg_mul_error_bound sc 2 = y⁻¹ := by
  have adj_101 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_mem_894 : 0 < sc.T := by linarith
  refine ⟨sc.T ^ (1 / 9 : ℝ), by positivity, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    have h_loc_102 : (sc.T ^ (1 / 9 : ℝ)) ^ 9 < (51 : ℝ) ^ 9 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_mem_894.le] at h_loc_102
    norm_num at h_loc_102
    have h1 := hT.1
    have h2 : (2334165173090451 : ℝ) < 10 ^ 5000 :=
      lt_of_lt_of_le (by norm_num : (2334165173090451 : ℝ) < 10 ^ 16) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact lt_irrefl _ ((h_loc_102.trans h2).trans_le h1)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h_mem_894.le, show (1 / 9 : ℝ) * ((9 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [show -((1 / 3 : ℝ) ^ 2) = -(1 / 9) by norm_num, Real.rpow_neg h_mem_894.le]

theorem prime_power_residue_error_le (sc : RationalUltrascale) (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {n m : ℕ} (hnm : n ≤ m) (hm1 : 1 ≤ m)
    (hm : (m : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    (n : ℝ) * (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 2 * √(m : ℝ) := by
  obtain ⟨y, hy0, h_arg_9691, h_loc_22349, h_loc_22616, hlo_101⟩ := exists_inverse_error_scale sc hT
  have adj_101 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_mem_894 : 0 < sc.T := by linarith
  have h_loc_23456 : (120 : ℝ) ≤ sc.T := by nlinarith [h_arg_9691, h_loc_22349, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 51) h_arg_9691 9]
  have he1 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have hf := approximation_exponent_le_six_div_sq sc
  have hδ : 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T ≤ 51 / sc.T := by
    have h2 : 120 / sc.T ^ 2 ≤ 1 / sc.T := by
      rw [div_le_div_iff₀ (by positivity) h_mem_894]; nlinarith
    have : 20 * (6 / sc.T ^ 2) = 120 / sc.T ^ 2 := by ring
    have h3 : 50 * (1 / sc.T) + 1 / sc.T = 51 / sc.T := by ring
    nlinarith
  have prime_bound_le : 0 ≤ 50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
    have := sc.ramification_index_pos
    have : 0 ≤ exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h_loc_12911 : (m : ℝ) ≤ y := hm.trans h_loc_22616
  have hsq : 1 ≤ √(m : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm1
  have key : (m : ℝ) * (51 / sc.T) ≤ y⁻¹ := by
    rw [← h_loc_22349]
    have hy1 : (1 : ℝ) ≤ y := by linarith
    calc (m : ℝ) * (51 / y ^ 9) ≤ y * (y / y ^ 9) := by gcongr
      _ = 1 / y ^ 7 := by field_simp
      _ ≤ 1 / y := by
          apply one_div_le_one_div_of_le hy0
          calc y = y ^ 1 := (pow_one y).symm
            _ ≤ y ^ 7 := pow_le_pow_right₀ hy1 (by norm_num)
      _ = y⁻¹ := one_div y
  rw [hlo_101]
  calc (n : ℝ) * (50 * sc.e + 20 * exists_uniform_approximation_exponent (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      ≤ (m : ℝ) * (51 / sc.T) := by gcongr
    _ ≤ y⁻¹ := key
    _ = y⁻¹ * 1 := (mul_one _).symm
    _ ≤ y⁻¹ * √(m : ℝ) := by gcongr

theorem entropy_le_scale {Pl : Type} [Fintype Pl] [DecidableEq Pl] {β : characteristic_locus → Pl → Fin 3} (hβ : Loc β) (sc : RationalUltrascale)
    (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (hPl : (Fintype.card Pl : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) : H β ≤ sc.G := by
  obtain ⟨y, hy0, h_arg_9691, h_loc_22349, h_loc_22616, -⟩ := exists_inverse_error_scale sc hT
  refine (entropy_le_log_card_of_loc hβ).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  have h_loc_12444 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hyT : 2 * y ≤ sc.T := by
    rw [← h_loc_22349]
    calc 2 * y ≤ y * y := by nlinarith
      _ = y ^ 2 := by ring
      _ ≤ y ^ 9 := pow_le_pow_right₀ hy1 (by norm_num)
  have form_nonneg_of_mem : (0 : ℝ) ≤ Fintype.card Pl := by positivity
  calc (Fintype.card Pl : ℝ) * Real.log 3 ≤ y * 2 := by
        gcongr
        · exact hPl.trans h_loc_22616
    _ ≤ sc.T := by linarith
    _ ≤ sc.G := sc.cubic_splitting_bound

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
