module
public import P.ScaleSeparationBounds_M46020

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ScaleSeparationBounds_1

open com_125 ExtendedRiemannHypothesis_1

variable {C₀ C PeriodGrowthBounds ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : RationalUltrascale} {h ε Θ : ℝ} {n κ rational_matrix_point_condition N : ℕ}
  (H : ScaleSeparationBounds_1 C₀ C PeriodGrowthBounds ϑ B K ce x sc h ε Θ n κ rational_matrix_point_condition N)
include H

theorem ultrascale_step_estimate : FiniteIndexData.SeparatedScaleBounds (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.one_le_ultrascale_threshold
  have h_le_889 := H.billion_le_scale
  have hh := H.one_le_height_2
  have hc := (log_threshold_lower_bounds C₀ K).1
  have matrix_submodule_eq : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.scale_pow_le_2
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have polynomial_relation_iff : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, h_le_889, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right matrix_submodule_eq (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have h_loc_16353 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ logarithmic_count_bound_1 C₀ K := pow_le_pow_right₀ h_loc_16353 (by omega)
      _ ≤ sc.ω.Λ := H.hS.bound_trans_eq

theorem pow_le_scale_of_index_le {m : ℕ} (hm : m ≤ logarithmic_count_bound_1 C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.one_le_theta hm).trans H.theta_pow_le_scale_1

theorem le_iff_of_bounded_relation : Θ ^ K ≤ sc.T := H.pow_le_scale_of_index_le (by have := (log_threshold_lower_bounds C₀ K).2; omega)

theorem nat_cast_le_scale : (N : ℝ) ≤ sc.T := H.size_le_theta_pow.trans (H.pow_le_scale_of_index_le (by have := (log_threshold_lower_bounds C₀ K).2; omega))

theorem theta_pow_le_scale_3 : Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.one_le_theta
  have h0 : 0 ≤ Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.theta_pow_le_scale_1
  calc Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5) = ((Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem twice_card_le_scale_power : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.one_le_theta
  have h_le_1350 : 2 ≤ Θ := by linarith [H.billion_le_parameter, H.le_theta_1]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.size_le_theta_pow h_le_1350 (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + exists_polynomial_gl_curve_of_nilpotent C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.theta_pow_le_scale_3

theorem mul_zero_le_inv_sqrt : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.one_le_ultrascale_threshold]) _

theorem neg_max_rpow_le (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.one_le_parameter_2
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.le_theta_1 (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem log_cost_le_time_sq : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.one_le_parameter
  have hh := H.one_le_height_2
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  have hk := H.one_le_integral_lift_1
  have hC := H.hC
  have hΘ := H.one_le_theta
  have h3 : 0 < period_growth_constant C₀ PeriodGrowthBounds := by unfold period_growth_constant; have := abs_nonneg PeriodGrowthBounds; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le log_height_linear_family) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log rational_matrix_point_condition + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (period_growth_constant C₀ PeriodGrowthBounds * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.period_growth_le.trans (mul_le_mul_of_nonneg_left H.log_nat_cast_le_self (mul_pos h3 H.cast_index_pos).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * period_growth_constant C₀ PeriodGrowthBounds * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) log_height_linear_family) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (period_growth_constant C₀ PeriodGrowthBounds * n * n)) ≤
      4 * C * period_growth_constant C₀ PeriodGrowthBounds * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (period_growth_constant C₀ PeriodGrowthBounds * n * n))
        = C * period_growth_constant C₀ PeriodGrowthBounds * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * period_growth_constant C₀ PeriodGrowthBounds * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.kappa_le_inv_sq hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * period_growth_constant C₀ PeriodGrowthBounds * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have h_loc_10796 : (n : ℝ) ^ exists_polynomial_gl_curve_of_nilpotent C₀ ≤ Θ ^ exists_polynomial_gl_curve_of_nilpotent C₀ :=
    pow_le_pow_left₀ (by positivity) (H.nat_cast_le_parameter_1.trans H.le_theta_1) _
  have mul_vec_eq_zero_of_det_ne_zero : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + exists_polynomial_gl_curve_of_nilpotent C₀) := by
    rw [pow_add]
    exact mul_le_mul H.size_le_theta_pow (H.inv_error_sq_mul_pow_le.trans h_loc_10796) (by positivity) (by positivity)
  have hxK : 4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9 ≤ Θ := H.hxK.trans H.le_theta_1
  have determinant_product_equations_of_pos : Θ ^ (2 * K + 1 + exists_polynomial_gl_curve_of_nilpotent C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.pow_le_scale_of_index_le (by have := (log_threshold_lower_bounds C₀ K).2; omega)
  have hT := H.one_le_ultrascale_threshold
  have h_loc_10516 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + exists_polynomial_gl_curve_of_nilpotent C₀) := by positivity
  have hQ : 0 ≤ 4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have det_102 : 4 * C * period_growth_constant C₀ PeriodGrowthBounds * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * period_growth_constant C₀ PeriodGrowthBounds * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * period_growth_constant C₀ PeriodGrowthBounds * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + exists_polynomial_gl_curve_of_nilpotent C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul mul_vec_eq_zero_of_det_ne_zero hxK hQ hq) log_height_linear_family
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (determinant_product_equations_of_pos.trans h_loc_10516) log_height_linear_family
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans det_102

theorem pow_mul_log_le_height : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.one_le_ultrascale_threshold
  have hh := H.one_le_height_2
  have log_height_linear_family : (0 : ℝ) ≤ h := by linarith
  have hc := (log_threshold_lower_bounds C₀ K).1
  have hme_102 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.scale_pow_le_2
  obtain ⟨s, hs0, h_le_1065⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg log_height_linear_family _, Real.rpow_inv_natCast_pow log_height_linear_family (by norm_num)⟩
  have h_le_1057 : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [h_le_1065, ← pow_mul]; exact hme_102
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have polynomial_relation_iff : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.scale_pow_le_2
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans h_le_1057
  have exh_100 : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left polynomial_relation_iff log_height_linear_family
        _ = s ^ 8 := by rw [← h_le_1065]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have adj_101 : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have h_loc_9582 : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.billion_le_scale
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) adj_101
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) h_le_1057 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left exh_100 adj_101
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right h_loc_9582 hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← h_le_1065]; ring

end ExtendedRiemannHypothesis_1.Base.LogarithmicScale.ScaleSeparationBounds_1
