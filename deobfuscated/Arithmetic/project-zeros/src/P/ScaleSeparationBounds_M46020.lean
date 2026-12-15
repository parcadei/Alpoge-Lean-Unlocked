module
public import P.UltrascalePowerBounds_M06661
public import P.NegMulErrorBound_M48366
public import P.SeparatedScaleBounds_M23067

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.LogarithmicScale

open com_125 ExtendedRiemannHypothesis_1

def exists_polynomial_gl_curve_of_nilpotent (C₀ : ℝ) : ℕ := 4 * ⌈C₀⌉₊ + 20

def period_growth_constant (C₀ PeriodGrowthBounds : ℝ) : ℝ := |PeriodGrowthBounds| + 4 * C₀ + 19

def logarithmic_constant (C₀ C : ℝ) : ℝ := Real.sqrt (2 * C₀ + 10) + 2 * C

def log_threshold (C₀ C ϑ B : ℝ) : ℝ := 10 * (logarithmic_constant C₀ C + C + 1) * (|B| / ϑ + 1)

def period_growth_scale (C₀ C PeriodGrowthBounds : ℝ) : ℝ := C * period_growth_constant C₀ PeriodGrowthBounds + 1 + logarithmic_constant C₀ C ^ 2

def logarithmic_count_bound_1 (C₀ : ℝ) (K : ℕ) : ℕ := 100 * (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5)

def logarithmic_threshold (C₀ C ϑ B : ℝ) : ℝ := max 3 (max (2 * C) (4 * log_threshold C₀ C ϑ B ^ 2))

def period_growth_threshold (C₀ C PeriodGrowthBounds ϑ B : ℝ) : ℝ :=
  max (10 ^ 9) (max ((C + 1) ^ (40 / 7 : ℝ)) (max (logarithmic_threshold C₀ C ϑ B ^ (1 / ϑ)) (4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9)))

theorem log_threshold_lower_bounds (C₀ : ℝ) (K : ℕ) : 2500 ≤ logarithmic_count_bound_1 C₀ K ∧ 2 * K + 2 + exists_polynomial_gl_curve_of_nilpotent C₀ ≤ logarithmic_count_bound_1 C₀ K := by
  unfold logarithmic_count_bound_1 exists_polynomial_gl_curve_of_nilpotent; constructor <;> omega

theorem growth_constant_pos_1 {C₀ C PeriodGrowthBounds : ℝ} (hC₀ : 0 < C₀) (hC : 0 < C) : 0 < period_growth_scale C₀ C PeriodGrowthBounds := by
  have h3 : 0 < period_growth_constant C₀ PeriodGrowthBounds := by unfold period_growth_constant; have := abs_nonneg PeriodGrowthBounds; linarith
  have := mul_pos hC h3
  unfold period_growth_scale; nlinarith [sq_nonneg (logarithmic_constant C₀ C)]

structure ScaleSeparationBounds_1 (C₀ C PeriodGrowthBounds ϑ B : ℝ) (K ce : ℕ) (x : ℝ) (sc : RationalUltrascale) (h ε Θ : ℝ) (n κ rational_matrix_point_condition N : ℕ) : Prop where
  hC₀ : 0 < C₀
  hC : 0 < C
  theta_pos_1 : 0 < ϑ
  billion_le_parameter : 10 ^ 9 ≤ x
  hxC : C + 1 ≤ x ^ (7 / 40 : ℝ)
  hxK : 4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9 ≤ x
  hn3 : 3 ≤ (n : ℝ)
  twice_const_le : 2 * C ≤ n
  four_mul_sq_le_size : 4 * log_threshold C₀ C ϑ B ^ 2 ≤ n
  hS : FiniteEntropy_1.UltrascalePowerBounds ce (logarithmic_count_bound_1 C₀ K) B x sc h
  hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8))
  hκ : κ = ⌈ε⁻¹ ^ 2⌉₊
  hxn : x ^ ϑ ≤ n
  hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)
  le_theta_1 : x ≤ Θ
  theta_pow_le_scale_1 : Θ ^ logarithmic_count_bound_1 C₀ K ≤ sc.T
  log_size_le : Real.log rational_matrix_point_condition ≤ PeriodGrowthBounds * n * Real.log n
  hN1 : 1 ≤ N
  hN2 : Θ ^ (2 * K) ≤ N
  size_le_theta_pow : (N : ℝ) ≤ Θ ^ (2 * K + 1)

theorem ultrascale_estimate {C₀ C PeriodGrowthBounds ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : RationalUltrascale} {h ε Θ : ℝ} {n κ rational_matrix_point_condition N : ℕ}
    (hC₀ : 0 < C₀) (hC : 0 < C) (theta_pos_1 : 0 < ϑ) (hx : period_growth_threshold C₀ C PeriodGrowthBounds ϑ B ≤ x)
    (hS : FiniteEntropy_1.UltrascalePowerBounds ce (logarithmic_count_bound_1 C₀ K) B x sc h) (hε : ε = (n : ℝ) ^ (-(2 * C₀ + 8)))
    (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊) (hxn : x ^ ϑ ≤ n) (hnx : (n : ℝ) ≤ x ^ (0.95 : ℝ)) (le_theta_1 : x ≤ Θ)
    (theta_pow_le_scale_1 : Θ ^ logarithmic_count_bound_1 C₀ K ≤ sc.T) (log_size_le : Real.log rational_matrix_point_condition ≤ PeriodGrowthBounds * n * Real.log n) (hN1 : 1 ≤ N)
    (hN2 : Θ ^ (2 * K) ≤ N) (size_le_theta_pow : (N : ℝ) ≤ Θ ^ (2 * K + 1)) :
    ScaleSeparationBounds_1 C₀ C PeriodGrowthBounds ϑ B K ce x sc h ε Θ n κ rational_matrix_point_condition N := by
  have h_loc_102 : (10 : ℝ) ^ 9 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (C + 1) ^ (40 / 7 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : logarithmic_threshold C₀ C ϑ B ^ (1 / ϑ) ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_le_4468 : 4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have h_loc_24493 : 0 ≤ logarithmic_threshold C₀ C ϑ B := le_trans (by norm_num) (le_max_left _ _)
  have h_loc_11501 : logarithmic_threshold C₀ C ϑ B ≤ n := by
    have h1 : (logarithmic_threshold C₀ C ϑ B ^ (1 / ϑ)) ^ ϑ ≤ x ^ ϑ :=
      Real.rpow_le_rpow (Real.rpow_nonneg h_loc_24493 _) hx3 theta_pos_1.le
    rw [← Real.rpow_mul h_loc_24493, one_div, inv_mul_cancel₀ theta_pos_1.ne', Real.rpow_one] at h1
    exact h1.trans hxn
  have integral_finset : 0 ≤ C + 1 := by linarith
  have hxC : C + 1 ≤ x ^ (7 / 40 : ℝ) := by
    have h1 : ((C + 1) ^ (40 / 7 : ℝ)) ^ (7 / 40 : ℝ) ≤ x ^ (7 / 40 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg integral_finset _) hx2 (by norm_num)
    rwa [← Real.rpow_mul integral_finset, show (40 / 7 : ℝ) * (7 / 40) = 1 by norm_num, Real.rpow_one] at h1
  exact ⟨hC₀, hC, theta_pos_1, h_loc_102, hxC, h_le_4468, le_trans (le_max_left _ _) h_loc_11501,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_loc_11501,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h_loc_11501, hS, hε, hκ, hxn, hnx, le_theta_1, theta_pow_le_scale_1,
    log_size_le, hN1, hN2, size_le_theta_pow⟩

namespace ScaleSeparationBounds_1

variable {C₀ C PeriodGrowthBounds ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : RationalUltrascale} {h ε Θ : ℝ} {n κ rational_matrix_point_condition N : ℕ}
  (H : ScaleSeparationBounds_1 C₀ C PeriodGrowthBounds ϑ B K ce x sc h ε Θ n κ rational_matrix_point_condition N)
include H

theorem one_le_parameter_2 : 1 ≤ x := le_trans (by norm_num) H.billion_le_parameter

theorem parameter_le_scale_2 : x ≤ sc.T :=
  (le_self_pow₀ H.one_le_parameter_2 (by have := (log_threshold_lower_bounds C₀ K).1; omega)).trans H.hS.hundred_le_thirtieth_power

theorem billion_le_scale : 10 ^ 9 ≤ sc.T := H.billion_le_parameter.trans H.parameter_le_scale_2

theorem one_le_ultrascale_threshold : 1 ≤ sc.T := le_trans (by norm_num) H.billion_le_scale

theorem one_le_theta : 1 ≤ Θ := H.one_le_parameter_2.trans H.le_theta_1

theorem one_le_height_2 : 1 ≤ h := (one_le_pow₀ H.one_le_ultrascale_threshold).trans H.hS.scale_pow_le_2

theorem cast_index_pos : (0 : ℝ) < n := by linarith [H.hn3]

theorem one_le_parameter : (1 : ℝ) ≤ n := by linarith [H.hn3]

theorem nat_cast_le_parameter_1 : (n : ℝ) ≤ x := by
  have := Real.rpow_le_rpow_of_exponent_le H.one_le_parameter_2 (show (0.95 : ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at this
  exact H.hnx.trans this

theorem one_le_log : 1 ≤ Real.log n := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, H.hn3])

theorem log_nat_cast_le_self : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos H.cast_index_pos]

theorem one_le_abs_norm_height_one_prime : (1 : ℝ) ≤ N := by exact_mod_cast H.hN1

theorem error_bound_nonneg : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := Real.rpow_nonneg (by linarith [H.one_le_ultrascale_threshold]) _

theorem neg_mul_error_bound_le_one : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.one_le_ultrascale_threshold (by norm_num)

theorem log_scale_le_2 : Real.log sc.T ≤ |B| / ϑ * Real.log n := by
  have hS := H.hS
  have hT := H.one_le_ultrascale_threshold
  have eva_108 : sc.ω.S.Nonempty := by
    rcases Finset.eq_empty_or_nonempty sc.ω.S with he | eva_108
    · have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [he, Finset.sum_empty] at h1
      norm_num at h1
    · exact eva_108
  obtain ⟨P, hP⟩ := eva_108
  have h_le_6472 : sc.lo ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2
  have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le H.one_le_height_2 hT
  have h2 : Real.log ((h * sc.T) ^ logarithmic_count_bound_1 C₀ K) ≤ Real.log sc.Y :=
    Real.log_le_log (by positivity) (hS.lower_scale_ge.trans h_le_6472)
  rw [Real.log_pow] at h2
  have h3 : Real.log sc.T ≤ Real.log (h * sc.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_left (by linarith) H.one_le_height_2)
  have hc : (1 : ℝ) ≤ logarithmic_count_bound_1 C₀ K := by
    have := (log_threshold_lower_bounds C₀ K).1
    exact_mod_cast (show 1 ≤ logarithmic_count_bound_1 C₀ K by omega)
  have h_loc_24669 : Real.log (h * sc.T) ≤ logarithmic_count_bound_1 C₀ K * Real.log (h * sc.T) :=
    le_mul_of_one_le_left (Real.log_nonneg h_loc_16353) hc
  have h4 : Real.log sc.T ≤ B * Real.log x := by linarith [hS.log_scale_le_3]
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg H.one_le_parameter_2
  have h5 : ϑ * Real.log x ≤ Real.log n := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.one_le_parameter_2]) ϑ) H.hxn
    rwa [Real.log_rpow (by linarith [H.one_le_parameter_2])] at this
  have abv_100 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hx0
  have theta_pos_1 := H.theta_pos_1
  have h7 : |B| * Real.log x ≤ |B| / ϑ * Real.log n :=
    calc |B| * Real.log x = |B| / ϑ * (ϑ * Real.log x) := by field_simp
      _ ≤ |B| / ϑ * Real.log n := mul_le_mul_of_nonneg_left h5 (div_nonneg (abs_nonneg B) theta_pos_1.le)
  linarith

theorem epsilon_pos_1 : 0 < ε := by rw [H.hε]; exact Real.rpow_pos_of_pos H.cast_index_pos _

theorem one_div_succ_le_one : ε ≤ 1 := by
  rw [H.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos H.one_le_parameter (by linarith [H.hC₀])

theorem one_le_inv_epsilon : 1 ≤ ε⁻¹ := (one_le_inv₀ H.epsilon_pos_1).mpr H.one_div_succ_le_one

theorem nat_rpow_neg_pos : 0 < (n : ℝ) ^ (-C₀) := Real.rpow_pos_of_pos H.cast_index_pos _

theorem adjoint_bound_le_one : (n : ℝ) ^ (-C₀) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos H.one_le_parameter (by linarith [H.hC₀])

theorem inv_neg_rpow_le_pow_ceil : ((n : ℝ) ^ (-C₀))⁻¹ ≤ (n : ℝ) ^ ⌈C₀⌉₊ := by
  rw [Real.rpow_neg H.cast_index_pos.le, inv_inv, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le H.one_le_parameter (Nat.le_ceil C₀)

theorem galois_stabilizer_infinite_place : ε = ((n : ℝ) ^ (-C₀) / (n : ℝ) ^ 4) ^ 2 := by
  have hn := H.cast_index_pos
  have e1 : ((n : ℝ) ^ (-C₀)) ^ 2 = (n : ℝ) ^ (-C₀ * 2) := by
    rw [Real.rpow_mul hn.le, Real.rpow_two]
  have e2 : ((n : ℝ) ^ 4) ^ 2 = (n : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [H.hε, div_pow, e1, e2, ← Real.rpow_sub hn]
  congr 1; ring

theorem log_inv_epsilon : Real.log ε⁻¹ = (2 * C₀ + 8) * Real.log n := by
  rw [Real.log_inv, H.hε, Real.log_rpow H.cast_index_pos]; ring

theorem one_le_integral_lift : ε⁻¹ ^ 2 ≤ κ := by rw [H.hκ]; exact Nat.le_ceil _

theorem one_le_integral_lift_1 : (1 : ℝ) ≤ κ := (one_le_pow₀ H.one_le_inv_epsilon).trans H.one_le_integral_lift

theorem kappa_le_inv_sq : (κ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by
  have h1 : (κ : ℝ) < ε⁻¹ ^ 2 + 1 := by
    rw [H.hκ]; exact Nat.ceil_lt_add_one (by have := H.one_le_inv_epsilon; positivity)
  have h2 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ H.one_le_inv_epsilon
  linarith

theorem inv_error_sq_mul_pow_le : ε⁻¹ ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent C₀ := by
  have hr := H.nat_rpow_neg_pos
  have form_nonneg_of_mem : (n : ℝ) ≠ 0 := H.cast_index_pos.ne'
  have e : ∀ ρ : ℝ, ρ ≠ 0 → (((ρ / (n : ℝ) ^ 4) ^ 2)⁻¹) ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ρ⁻¹ ^ 4 := by
    intro ρ hρ; field_simp
  have hri : 0 ≤ ((n : ℝ) ^ (-C₀))⁻¹ := inv_nonneg.mpr hr.le
  calc ε⁻¹ ^ 2 * (n : ℝ) ^ 4 = (n : ℝ) ^ 20 * ((n : ℝ) ^ (-C₀))⁻¹ ^ 4 := by rw [H.galois_stabilizer_infinite_place, e _ hr.ne']
    _ ≤ (n : ℝ) ^ 20 * ((n : ℝ) ^ ⌈C₀⌉₊) ^ 4 := by
      gcongr
      exact H.inv_neg_rpow_le_pow_ceil
    _ = (n : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent C₀ := by rw [exists_polynomial_gl_curve_of_nilpotent, ← pow_mul]; ring

theorem log_mul_card_le : Real.log ((κ : ℝ) * n) ≤ (4 * C₀ + 18) * Real.log n := by
  have val_151 := H.one_le_integral_lift_1
  have he0 : ε⁻¹ ≠ 0 := inv_ne_zero H.epsilon_pos_1.ne'
  have h1 : Real.log ((κ : ℝ) * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
    Real.log_le_log (mul_pos (by linarith) H.cast_index_pos) (mul_le_mul_of_nonneg_right H.kappa_le_inv_sq H.cast_index_pos.le)
  have e1 : Real.log (2 * ε⁻¹ ^ 2 * n) = Real.log 2 + 2 * Real.log ε⁻¹ + Real.log n := by
    rw [Real.log_mul (mul_ne_zero two_ne_zero (pow_ne_zero 2 he0)) H.cast_index_pos.ne',
      Real.log_mul two_ne_zero (pow_ne_zero 2 he0), Real.log_pow]
    push_cast; ring
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith [H.hn3])
  rw [e1, H.log_inv_epsilon] at h1
  nlinarith

theorem period_growth_le : Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n) ≤ period_growth_constant C₀ PeriodGrowthBounds * n * Real.log n := by
  have h1 := H.log_mul_card_le
  have hl := H.one_le_log
  have hn := H.one_le_parameter
  have log_size_le : Real.log rational_matrix_point_condition ≤ |PeriodGrowthBounds| * n * Real.log n :=
    H.log_size_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self PeriodGrowthBounds) H.cast_index_pos.le)
      (by linarith))
  have a1 : (n : ℝ) ≤ n * Real.log n := by nlinarith
  have a2 : Real.log n ≤ n * Real.log n := by nlinarith
  have a3 : (4 * C₀ + 18) * Real.log n ≤ (4 * C₀ + 18) * (n * Real.log n) :=
    mul_le_mul_of_nonneg_left a2 (by linarith [H.hC₀])
  have e : period_growth_constant C₀ PeriodGrowthBounds * n * Real.log n =
      |PeriodGrowthBounds| * n * Real.log n + n * Real.log n + (4 * C₀ + 18) * (n * Real.log n) := by
    unfold period_growth_constant; ring
  rw [e]; linarith

end ScaleSeparationBounds_1

end ExtendedRiemannHypothesis_1.Base.LogarithmicScale
