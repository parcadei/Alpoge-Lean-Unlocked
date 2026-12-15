module

public import P.LogPlaceWeightSum_M71969

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1

theorem log_one_add_le_one_add_pow {θ Z : ℝ} {m : ℕ} (int_109 : 0 ≤ Z) (h_ne_zero_1249 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg int_109 m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem log_sq_le_sixteen_sqrt {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have rea_104 : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have h_loc_20398 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, rea_104, Real.sq_sqrt h0]
  have exh_100 : Real.log h = 4 * Real.log r := by
    rw [← h_loc_20398, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have hlo_200 : 0 ≤ Real.log h := Real.log_nonneg hh
  have h_le_6019 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [exh_100]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [rea_104]

theorem log_error_of_large_height (C Z h θ x s extension_set_of_finset : ℝ) (m : ℕ) (int_109 : 100 ≤ Z) (h_loc_21661 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (h_loc_21712 : x ≤ Z) (h_ne_zero_1249 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (extension_size_le : |extension_set_of_finset| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (wed_100 : x ^ 6 * s ≤ Z) :
    C * extension_set_of_finset * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have map_zeta_ratio : 1 ≤ Z := by linarith
  have h_diff : 0 < Z := by linarith
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ map_zeta_ratio) hh
  have log_height_linear_family : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have exh_100 : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h_loc_17006 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos h_diff; linarith
  have h_le_2154 : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_le_4103 := log_one_add_le_one_add_pow h_diff.le h_ne_zero_1249 hθ
  have height_cons_one_le_sum : 0 ≤ x ^ 6 * s := by positivity
  have h_loc_20566 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg h_ne_zero_1249 (mul_nonneg log_height_linear_family.le height_cons_one_le_sum)
      have t2 := mul_le_mul_of_nonneg_left h_le_3732 h_ne_zero_1249
      rw [mul_one] at t2
      linarith
    have level_ne_one : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have h_le_7172 : 0 ≤ Real.log Z := Real.log_nonneg map_zeta_ratio
  have h_le_7533 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_le_4614 : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have h_le_8257 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have h_le_3051 : 0 ≤ Real.log h := Real.log_nonneg h_le_3732
  set M : ℝ := Z ^ (m + 1) with hM
  have h_mem_91 : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have h_le_8228 : Z ^ m ≤ M := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have hM1 : 1 ≤ M := le_trans map_zeta_ratio h_mem_91
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at exh_100 ⊢
  have h_le_3902 : 0 ≤ Λ := by rw [exh_100]; positivity
  have h_le_3539 : Λ ≤ Real.log h + 26 * M := by rw [exh_100]; linarith
  have h_le_2931 : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ h_le_3902 h_le_3539 2
    have h2 := log_sq_le_sixteen_sqrt h_le_3732
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have h_loc_19404 : C * extension_set_of_finset * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * extension_set_of_finset * Z ^ 20 ≤ |C * extension_set_of_finset * Z ^ 20| := le_abs_self _
      _ = |C| * |extension_set_of_finset| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have h_le_3814 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have h_loc_14307 : C * extension_set_of_finset * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * extension_set_of_finset * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right h_loc_19404 h_le_3814
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ map_zeta_ratio (by omega)
      _ ≤ h := hh
  have analytic_geometry : 0 ≤ |C| := abs_nonneg C
  have h_le_6893 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ map_zeta_ratio (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have h_loc_20222 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt log_height_linear_family.le
  have h_exists_153 : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have h_ne_zero_1215 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans h_le_6893 hsq) h_ne_zero_1215
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have h_loc_15676 : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ map_zeta_ratio (by omega)) hh
  have h_le_4998 : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ map_zeta_ratio (by omega)
  have ten_101 : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have h_le_5993 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have h_le_3794 : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← ten_101] at h_le_3794
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end ExtendedRiemannHypothesis_1
