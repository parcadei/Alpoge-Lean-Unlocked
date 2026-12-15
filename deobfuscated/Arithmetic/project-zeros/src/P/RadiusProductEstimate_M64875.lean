module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.RealPower

theorem radius_product_estimate {N r r' H ε e κ : ℝ} {K : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r')
    (hH : 0 ≤ H) (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) (he : 0 < e) (h_le_6597 : e ≤ (ε / (40 * N * r * r')) ^ 4)
    (hκ : 0 ≤ κ)
    (hK1 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : 152 * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    e + 2 * κ ≤ 1 ∧
    2 * N * r * r' + ε / 2 + 2 * κ * N * (8 * N * r * r' / e) ≤ 8 * N * r * r' / e * e ∧
    2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * (8 * N * r * r' / e) ≤
      ε / 2 ∧
    8 * N * r * r' / e * (N * H) + N * (H + r * r) + N * (r * r) < K * (ε / 2) := by
  have lie_103 : 0 ≤ N := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h_ne_zero_529 : 0 ≤ r' := by linarith
  have log_size_le : N ≤ N * r := le_mul_of_one_le_right lie_103 hr
  have h_le_844 : N * r ≤ N * r * r' := le_mul_of_one_le_right (by linarith) hr'
  have h_le_2632 : r ≤ N * r := le_mul_of_one_le_left hr0 hN
  have hM1 : 1 ≤ N * r * r' := by linarith
  have hG : N * r * r' ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * r * r' * (H + 1) by ring]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_1383 : N * (H + 1) ≤ N * (H + 1) * r * r' := by
    rw [show N * (H + 1) * r * r' = N * (H + 1) * (r * r') by ring]
    exact le_mul_of_one_le_right (mul_nonneg lie_103 (by linarith)) (one_le_mul_of_one_le_of_one_le hr hr')
  have hden : (0 : ℝ) < 40 * N * r * r' := by linarith
  have exc_101 : 0 < ε / (40 * N * r * r') := div_pos hε hden
  have h_loc_7013 : ε / (40 * N * r * r') ≤ ε / 40 :=
    div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have mem_base_of_mem_dvr_localizations : ε / (40 * N * r * r') ≤ 1 := by linarith
  have analytic_estimate_of_local_bounds : (ε / (40 * N * r * r')) ^ 4 ≤ ε / (40 * N * r * r') :=
    pow_le_of_le_one exc_101.le mem_base_of_mem_dvr_localizations (by norm_num)
  have h_le_4434 : 40 * e ≤ ε := by linarith
  have he1 : e ≤ 1 / 40 := by linarith
  obtain ⟨X, h_loc_21112⟩ : ∃ X, X = N * (H + 1) * r * r' / e := ⟨_, rfl⟩
  rw [← h_loc_21112] at hK1 hK2
  have hXe : X * e = N * (H + 1) * r * r' := by
    rw [h_loc_21112]
    exact div_mul_cancel₀ _ he.ne'
  have hGX : N * (H + 1) * r * r' ≤ X := by
    rw [h_loc_21112, le_div_iff₀ he]
    nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_loc_24386 : 0 < X := by linarith
  have hX2 : X ^ 2 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_4943 : X ^ 3 ≤ X ^ 4 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_3383 : X ^ 2 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_le_112 : X ^ 1 ≤ X ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_loc_16845 : X ^ 1 ≤ X ^ 2 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_loc_7209 : 1 ≤ X ^ 4 := one_le_pow₀ hX1
  have h_le_3909 : 1 ≤ X ^ 3 := one_le_pow₀ hX1
  have hXC : X ^ 4 ≤ X ^ (152 : ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) ≤ 152 by norm_num)
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  obtain ⟨q, h_arg_1052⟩ : ∃ q, q = κ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  rw [← h_arg_1052] at hK1
  have tan_101 : 0 ≤ q := h_arg_1052 ▸ Real.rpow_nonneg hκ _
  have h_loc_3825 : κ = q ^ 4 := by
    rw [h_arg_1052, ← Real.rpow_natCast, ← Real.rpow_mul hκ]
    norm_num
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h_loc_11889 : 152 * X ^ 4 * q ≤ 1 := by
    have h1 : q ≤ (K + 1) * q := le_mul_of_one_le_left tan_101 (by linarith)
    have h2 : 152 * X ^ 4 ≤ 152 * X ^ (152 : ℝ) := by linarith
    calc 152 * X ^ 4 * q ≤ 152 * X ^ (152 : ℝ) * ((K + 1) * q) :=
          mul_le_mul h2 h1 tan_101 (by linarith)
      _ ≤ 1 := hK1
  have tangent_size_one_of_height_axioms : q ≤ 1 / 152 := by nlinarith [mul_le_mul_of_nonneg_right h_loc_7209 tan_101]
  have h_loc_11424 : κ ≤ q := by
    rw [h_loc_3825]
    exact pow_le_of_le_one tan_101 (by linarith) (by norm_num)
  have hKX : 152 * X ^ 4 ≤ K := by linarith
  have ha0 : 0 ≤ 8 * N * r * r' / e := div_nonneg (by linarith) he.le
  have hae : 8 * N * r * r' / e * e = 8 * N * r * r' := div_mul_cancel₀ _ he.ne'
  have h_loc_23074 : 8 * N * r * r' / e ≤ 8 * X := by
    rw [h_loc_21112, div_le_iff₀ he,
      show 8 * (N * (H + 1) * r * r' / e) * e = 8 * (N * (H + 1) * r * r') by
        rw [mul_assoc, div_mul_cancel₀ _ he.ne']]
    linarith
  have hNX : N ≤ X := by linarith
  have h_le_6300 : N * H ≤ X := by linarith
  have analytic_differentiability_14 : N * r * r' ≤ X := by linarith
  have hrX : r ≤ X := by linarith
  have h_le_1060 : N * r ≤ X := by linarith
  have h_le_4560 : 40 ≤ ε * X := by
    have h := mul_le_mul_of_nonneg_right h_le_4434 h_loc_24386.le
    linarith
  have h_le_7065 : κ * N * (8 * N * r * r' / e) ≤ q * X * (8 * X) :=
    mul_le_mul (mul_le_mul h_loc_11424 hNX lie_103 tan_101) h_loc_23074 ha0 (mul_nonneg tan_101 h_loc_24386.le)
  have h_loc_12692 := mul_le_mul_of_nonneg_right hX2 tan_101
  have h_loc_22018 := mul_le_mul_of_nonneg_right h_le_4943 tan_101
  have hsq : √r' ≤ r' := by
    have h := Real.sqrt_le_sqrt (show r' ≤ r' ^ 2 by nlinarith)
    rwa [Real.sqrt_sq h_ne_zero_529] at h
  have h_le_4414 : 0 ≤ √r' := Real.sqrt_nonneg _
  obtain ⟨t, h_arg_10601⟩ : ∃ t, t = ε / (40 * N * r * r') := ⟨_, rfl⟩
  rw [← h_arg_10601] at exc_101 analytic_estimate_of_local_bounds h_le_6597
  have h_le_2318 : N * r * r' * t * 40 = ε := by
    rw [h_arg_10601, show N * r * r' * (ε / (40 * N * r * r')) * 40 =
      ε / (40 * N * r * r') * (40 * N * r * r') by ring]
    exact div_mul_cancel₀ ε hden.ne'
  have h4 : e + 2 * κ ≤ (t + 2 * q) ^ 4 := by
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (t + 2 * q) ^ 4 =
        t ^ 4 + 16 * q ^ 4 + (8 * (t ^ 3 * q) + 24 * (t ^ 2 * q ^ 2) + 32 * (t * q ^ 3)) := by ring
    have h3 := mul_nonneg (pow_nonneg exc_101.le 3) tan_101
    have h2 := mul_nonneg (pow_nonneg exc_101.le 2) (pow_nonneg tan_101 2)
    have h1 := mul_nonneg exc_101.le (pow_nonneg tan_101 3)
    have h0 := pow_nonneg tan_101 4
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_loc_3825]
    linarith
  have hw : (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ t + 2 * q := by
    have h_le_3817 : (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ := by norm_num
    calc (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ ((t + 2 * q) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h4 (by norm_num)
      _ = t + 2 * q := by
          rw [h_le_3817]
          exact Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  have hA1 : N * r * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ) ≤ N * r * √r' * (t + 2 * q) :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg lie_103 hr0) h_le_4414)
  have hA2 : N * r * √r' ≤ N * r * r' := mul_le_mul_of_nonneg_left hsq (mul_nonneg lie_103 hr0)
  have complex_derivative_eq : N * r * √r' * t ≤ N * r * r' * t := mul_le_mul_of_nonneg_right hA2 exc_101.le
  have matrix_differential_eq : N * r * √r' * q ≤ X * q := mul_le_mul_of_nonneg_right (hA2.trans analytic_differentiability_14) tan_101
  have matrix_submodule_law : N * κ ≤ X * q := mul_le_mul hNX h_loc_11424 hκ h_loc_24386.le
  have h_le_8763 : (22 * X * q + 16 * X ^ 2 * q) * X ≤ 38 * (X ^ 4 * q) := by linarith
  have h_loc_7128 : 22 * X * q + 16 * X ^ 2 * q ≤ ε / 4 := by
    have h : (22 * X * q + 16 * X ^ 2 * q) * X ≤ ε / 4 * X := by linarith
    exact le_of_mul_le_mul_right h h_loc_24386
  have hB1 : 8 * N * r * r' / e * (N * H) ≤ 8 * X * X :=
    mul_le_mul h_loc_23074 h_le_6300 (mul_nonneg lie_103 hH) (by linarith)
  have submodule_independence : N * (r * r) ≤ X * X := by
    rw [show N * (r * r) = N * r * r by ring]
    exact mul_le_mul h_le_1060 hrX hr0 h_loc_24386.le
  have finite_module_eq := mul_le_mul_of_nonneg_left h_le_4560 (pow_nonneg h_loc_24386.le 3)
  have finsupp_identity := mul_le_mul_of_nonneg_right hKX hε.le
  refine ⟨by linarith, ?_, by linarith, by linarith⟩
  rw [hae]
  linarith

end ExtendedRiemannHypothesis_1.Sub_100.RealPower

