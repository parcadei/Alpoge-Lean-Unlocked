module

public import P.NegMulErrorBound_M48366
public import P.ScaledEntropyErrorLeInvPow_M44968
public import P.ExistsIterateCloseToConstant_M47972

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

variable {sc : RationalUltrascale}

theorem scale_error_le_neg_mul_bound (hT : modular_divisibility_data_condition_1 sc) : 1000 * sc.T * sc.e ≤ neg_mul_error_bound sc 1 := by
  obtain ⟨adj_101, -, he⟩ := hT
  have pol_110 : (1000 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 4) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) adj_101)
  clear adj_101
  have h_loc_18580 : 0 < sc.T := by linarith
  have hsplit : sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ)) := by
    calc sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) := by rw [Real.rpow_one]
      _ = sc.T ^ ((1 : ℝ) + -20) := (Real.rpow_add h_loc_18580 _ _).symm
      _ = sc.T ^ (-(1 / 3 : ℝ) + -(56 / 3)) := by norm_num
      _ = _ := Real.rpow_add h_loc_18580 _ _
  have h_loc_18716 : sc.T ^ (-(56 / 3 : ℝ)) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv : sc.T ^ (-1 : ℝ) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) pol_110
  have hpos : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg h_loc_18580.le _
  unfold neg_mul_error_bound
  rw [pow_one]
  calc 1000 * sc.T * sc.e ≤ 1000 * (sc.T * sc.T ^ (-20 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h_loc_18580.le) (by norm_num)
    _ = 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ))) := by rw [hsplit]
    _ ≤ 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * (1 / 1000)) := by gcongr; linarith
    _ = sc.T ^ (-(1 / 3 : ℝ)) := by ring

theorem tau_mul_cube_le_fourth_pow : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_4907 := sc.tau_pos
  have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tau_eq_1
  have combined_bound_eq : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 / sc.T ^ 4 * sc.T ^ 4 := by gcongr
    _ = sc.e ^ 4 := by field_simp

theorem bin_entropy_add_le_sq {π L : ℝ} (h0 : 0 ≤ π) (hπ : π ≤ sc.e ^ 4) (hL : π * L ≤ sc.e ^ 4) :
    Real.binEntropy π + π * L ≤ (2 * sc.e) ^ 2 := by
  have he := sc.ramification_index_pos
  have he1 := sc.ultrascale_error_le
  have h_le_7972 : sc.e ^ 2 ≤ 1 := by nlinarith
  have h_lt_1240 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hb := bin_entropy_le_three_mul_rpow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ sc.e ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (sc.e ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = sc.e ^ 3 := by rw [← Real.rpow_natCast sc.e 4, ← Real.rpow_mul he.le]; norm_num
  have h_loc_4200 : sc.e ^ 3 ≤ sc.e ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (sq_nonneg sc.e)
    nlinarith
  have h_le_1452 : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_le_7972 (sq_nonneg sc.e)
    nlinarith
  nlinarith

theorem scale_error_le_twice : exists_uniform_approximation_exponent (sc.τ / 5) sc.T ≤ 2 * sc.e := by
  have he := sc.ramification_index_pos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have h_le_4907 := sc.tau_pos
  have hc := tau_mul_cube_le_fourth_pow (sc := sc)
  have combined_bound_eq : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h1 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left combined_bound_eq h_le_4907.le) hc
  have h2 : sc.τ ≤ sc.e ^ 4 := by nlinarith
  unfold exists_uniform_approximation_exponent
  rw [show 2 * sc.e = √((2 * sc.e) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (bin_entropy_add_le_sq (by positivity) (by linarith) (by nlinarith))

theorem ten_mul_rpow_le_scale (hT : modular_divisibility_data_condition_1 sc) : 10 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have h_loc_21473 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_loc_21473
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg h_loc_18580.le _
  have h_loc_23 : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have h_loc_2716 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [h_loc_23] at h_loc_21473
    exact (not_le.2 hlt) h_loc_21473
  have hu2 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h_loc_2716 hu0
  rw [h_loc_23]
  nlinarith

theorem squared_log_error_le_lambda {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_loc_18399 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ^ 2 ≤ Λ := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = N * (G + 2) := ⟨_, rfl⟩
  rw [← hS']
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have h_le_1781 : N ≤ G := by linarith
  have lie_103 : 0 ≤ N := by linarith
  have h_mem_1797 : 0 < S' := by rw [hS']; positivity
  have h_le_2321 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_le_1781 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by rw [le_div_iff₀ he]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have exh_100 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨I, hI⟩ : ∃ I, I = N * G + 2000 * N * S' * Real.log (2 * S' / e) := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_le_1781 (by linarith)) (by positivity) (by norm_num)
      have differential_eq : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left exh_100 (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul h_le_1781 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hsq : (e * I) ^ 2 ≤ (16001 * G ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hinner 2
  have h_le_7418 : (16001 : ℝ) ^ 2 ≤ G ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have hlo_156 : (16001 * G ^ 5) ^ 2 ≤ G ^ 20 := by
    have e1 : (16001 * G ^ 5) ^ 2 = 16001 ^ 2 * G ^ 10 := by ring
    have e2 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right h_le_7418 (by positivity)
  have h_loc_10555 : G ^ 20 ≤ Λ * e ^ 2 := by
    have h_loc_7060 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 2 = G ^ 20 * (1 / e) ^ 18 := by field_simp <;> ring
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 18 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_loc_7060)
    have h3 : (G / e) ^ 20 * e ^ 2 ≤ Λ * e ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hfin : I ^ 2 * e ^ 2 ≤ Λ * e ^ 2 := by
    have : (e * I) ^ 2 = I ^ 2 * e ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin (by positivity)

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition.NonnegativeLogarithms
