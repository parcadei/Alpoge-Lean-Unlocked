module

public import P.ProductBoxFamily_M54296

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.LogWeights

open com_125 Ari_102 MetricCone

theorem norm_le_dist_add_norm {w : com_125.FlatUltrafilterModel} (x y : w.A.M.F) : isi_100 x ≤ dist x y + isi_100 y := by
  have h1 := dist_sq_eq_symm_integral x y
  have h2 := (abs_le.mp (abs_bilinear_form_le_1 x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := matrix_norm_nonneg x
  have h5 := matrix_norm_nonneg y
  nlinarith [sq_nonneg (isi_100 x - isi_100 y - dist x y), sq_nonneg (isi_100 x - isi_100 y + dist x y)]

theorem le_sqrt_mul_rpow_of_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

theorem succ_mul_radius_le {T G σ' R k : ℝ} (pol_110 : 1 ≤ T) (hle_120 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (hlo_118 : 0 ≤ R)
    (hR : R ≤ G ^ 7) : (k + 1) * R ≤ 2 * (σ' * G * T) ^ 8 := by
  have continuous_matrix_eq : 1 ≤ G := pol_110.trans hle_120
  have h2 : k + 1 ≤ 2 * T := by linarith
  have e1 : G ^ 7 ≤ G ^ 8 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have e2 : T ≤ T ^ 8 := le_self_pow₀ pol_110 (by norm_num)
  have spe_100 : (1 : ℝ) ≤ σ' ^ 8 := one_le_pow₀ hσ
  have finite_prime_condition_of_max_valuation_diff : G ^ 7 * T ≤ σ' ^ 8 * G ^ 8 * T ^ 8 := by
    have a := mul_le_mul e1 e2 (by linarith) (pow_nonneg (by linarith) _)
    have b := mul_le_mul_of_nonneg_right spe_100
      (mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ G) 8) (pow_nonneg (by linarith : (0 : ℝ) ≤ T) 8))
    have integral_polynomial_hypothesis_of_aux_conditions : σ' ^ 8 * G ^ 8 * T ^ 8 = σ' ^ 8 * (G ^ 8 * T ^ 8) := by ring
    linarith
  calc (k + 1) * R ≤ (2 * T) * G ^ 7 := mul_le_mul h2 hR hlo_118 (by linarith)
    _ = 2 * (G ^ 7 * T) := by ring
    _ ≤ 2 * (σ' ^ 8 * G ^ 8 * T ^ 8) := by linarith
    _ = 2 * (σ' * G * T) ^ 8 := by ring

theorem integer_index_bound_2 {T G σ' hi k integer_index_set : ℝ} (pol_110 : 1 ≤ T) (hle_120 : T ≤ G) (hσ : 1 ≤ σ') (hk : k ≤ T) (matrix_comparison_of_local_data : 0 ≤ k)
    (h_loc_20222 : σ' + hi ≤ k * σ') (h_ne_zero_710 : 0 ≤ σ' + hi) (h : integer_index_set ≤ (k + 1) * ((σ' + hi) * G ^ 20)) :
    integer_index_set ≤ 4 * (σ' * G * T) ^ 23 := by
  have continuous_matrix_eq : 1 ≤ G := pol_110.trans hle_120
  have h_le_6533 : 0 ≤ σ' := by linarith
  have h2 : k + 1 ≤ 2 * T := by linarith
  have h3 : σ' + hi ≤ σ' * T := h_loc_20222.trans (by nlinarith)
  have e1 : σ' ≤ σ' ^ 23 := le_self_pow₀ hσ (by norm_num)
  have spe_100 : G ^ 20 * T ^ 2 ≤ G ^ 23 * T ^ 23 :=
    mul_le_mul (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)) (pow_le_pow_right₀ pol_110 (by norm_num))
      (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h4 : σ' * G ^ 20 * T ^ 2 ≤ (σ' * G * T) ^ 23 := by
    calc σ' * G ^ 20 * T ^ 2 = σ' * (G ^ 20 * T ^ 2) := by ring
      _ ≤ σ' ^ 23 * (G ^ 23 * T ^ 23) :=
          mul_le_mul e1 spe_100 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg h_le_6533 _)
      _ = (σ' * G * T) ^ 23 := by ring
  have h5 : 0 ≤ (σ' * G * T) ^ 23 := pow_nonneg (mul_nonneg (mul_nonneg h_le_6533 (by linarith)) (by linarith)) _
  calc integer_index_set ≤ (k + 1) * ((σ' + hi) * G ^ 20) := h
    _ ≤ (2 * T) * ((σ' * T) * G ^ 20) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_right h3 (pow_nonneg (by linarith) _))
          (mul_nonneg h_ne_zero_710 (pow_nonneg (by linarith) _)) (by linarith)
    _ = 2 * (σ' * G ^ 20 * T ^ 2) := by ring
    _ ≤ 4 * (σ' * G * T) ^ 23 := by linarith

theorem log_growth_estimate_2 {k c cs cp : ℕ} {m Θ hi PrimeToLevelData log_growth_bound_1 : ℝ} (prime_measure_eq_4 : 3 ≤ k) (hc : 1000 ≤ c) (hPl : 2 * cp ≤ cs)
    (hhi : 0 ≤ hi) (h_le_60 : 0 ≤ log_growth_bound_1) (h_loc_10017 : m ≤ Θ) (hm0 : 0 ≤ m) (h_le_5806 : 0 < cs → 1 ≤ Θ)
    (h_loc_9699 : log_growth_bound_1 ^ 2 ≤ 4 * (cs : ℝ) * (m + Θ + 1)) :
    14 * ((k : ℝ) + 1) * log_growth_bound_1 + 2 * (cp : ℝ) ≤ c * Θ ^ 2 * ((cs : ℝ) * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) / 2 := by
  have h_loc_11924 : (3 : ℝ) ≤ k := by exact_mod_cast prime_measure_eq_4
  have h_loc_130 : (2 : ℝ) * cp ≤ cs := by exact_mod_cast hPl
  have h_le_4414 : 0 ≤ hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := mul_nonneg hhi (Real.sqrt_nonneg _)
  have h_le_4651 : (1000 : ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.eq_zero_or_pos cs with h0 | hpos
  · have hV : log_growth_bound_1 ^ 2 ≤ 0 := by
      have := h_loc_9699
      rw [h0, Nat.cast_zero, mul_zero, zero_mul] at this
      exact this
    have h_loc_17046 : log_growth_bound_1 = 0 := (pow_eq_zero_iff (n := 2) (by norm_num)).mp (le_antisymm hV (sq_nonneg _))
    have hcp : cp = 0 := by omega
    rw [h_loc_17046, hcp, h0]; simp
  · have hΘ : 1 ≤ Θ := h_le_5806 hpos
    have h_loc_986 : (1 : ℝ) ≤ cs := by exact_mod_cast hpos
    set V : ℝ := 4 * (cs : ℝ) * (m + Θ + 1) with h_arg_13208
    have hV1 : 1 ≤ V := by
      have := one_le_mul_of_one_le_of_one_le h_loc_986 (by linarith : (1 : ℝ) ≤ m + Θ + 1)
      rw [h_arg_13208]; linarith
    have h_le_4700 : V ≤ V ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV1 (by linarith : (0 : ℝ) ≤ V)
      rw [sq]; linarith
    have h_le_4902 : log_growth_bound_1 ≤ V := le_sqrt_mul_rpow_of_sq_le h_le_60 (by linarith) (h_loc_9699.trans h_le_4700)
    have h_le_1350 : Θ ≤ Θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hΘ (by linarith : (0 : ℝ) ≤ Θ)
      rw [sq]; linarith
    have h_le_2144 : V ≤ 12 * (cs : ℝ) * Θ ^ 2 := by
      have a := mul_le_mul_of_nonneg_left (by linarith : m + Θ + 1 ≤ 3 * Θ) (by positivity : (0 : ℝ) ≤ 4 * cs)
      have b := mul_le_mul_of_nonneg_left h_le_1350 (by positivity : (0 : ℝ) ≤ 12 * cs)
      rw [h_arg_13208]; linarith
    have evr_100 : 14 * ((k : ℝ) + 1) * log_growth_bound_1 ≤ 14 * (2 * k) * (12 * (cs : ℝ) * Θ ^ 2) :=
      mul_le_mul (by linarith) (h_le_4902.trans h_le_2144) h_le_60 (by positivity)
    have blm_100 : (2 : ℝ) * cp ≤ 2 * k * cs * Θ ^ 2 := by
      have h1 : (1 : ℝ) ≤ k * Θ ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hΘ)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs)
      linarith
    have def_100 : (0 : ℝ) ≤ k * cs * Θ ^ 2 := by positivity
    have par_102 : (0 : ℝ) ≤ c * Θ ^ 2 * cs * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) := mul_nonneg (by positivity) h_le_4414
    have auxiliary_height_bound := mul_le_mul_of_nonneg_right (by linarith : (676 : ℝ) ≤ c) def_100
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.LogWeights
