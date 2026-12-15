import Mathlib
import P.ArithmeticAction_M22590
import P.EllipticPolynomialMatrixIdentity_M71195
import P.ValuativeRankOneBounds_M62595
import P.ProjectiveImageCriterion_M12491

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1

namespace eventually_zero_of_wronskian_eq_zero

open Complex


open Complex ArithmeticFunction

theorem norm_sigma_series_le (k : ℕ) (hk : k ≤ 5) (q : ℂ) (hq : ‖q‖ ≤ 1 / 100000) :
    ‖∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) * q ^ ((n : ℕ) : ℤ)‖ ≤ 1001 / 1000 * ‖q‖ := by
  set r := ‖q‖ with hr
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := norm_nonneg _
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((ArithmeticFunction.sigma k n : ℕ) : ℂ) * q ^ (n : ℤ))]
  have h0 : 0 ≤ 64 * r := by positivity
  have h1 : 64 * r < 1 := by linarith
  have hs := (hasSum_geometric_of_lt_one h0 h1).mul_left r
  have hb : ∀ n : ℕ, ‖((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℂ) * q ^ (((n + 1 : ℕ)) : ℤ)‖ ≤ r * (64 * r) ^ n := by
    intro n
    rw [zpow_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    have hn : ArithmeticFunction.sigma k (n + 1) ≤ 64 ^ n := by
      calc ArithmeticFunction.sigma k (n + 1) ≤ (n + 1) ^ (k + 1) := sigma_le_pow_succ k (n + 1)
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2 ^ n) ^ 6 := Nat.pow_le_pow_left (Nat.lt_two_pow_self) 6
        _ = 64 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hn' : ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) ≤ (64 : ℝ) ^ n := by exact_mod_cast hn
    calc ((ArithmeticFunction.sigma k (n + 1) : ℕ) : ℝ) * r ^ (n + 1) ≤ (64 : ℝ) ^ n * r ^ (n + 1) := by gcongr
      _ = r * (64 * r) ^ n := by rw [mul_pow, pow_succ]; ring
  have key := tsum_of_norm_bounded hs hb
  refine key.trans ?_
  have h2 : 0 < 1 - 64 * r := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ h2]
  nlinarith

theorem exponential_decay_estimate (y : ℝ) (hy : 2 ≤ y) : Real.exp (-(2 * Real.pi * y)) ≤ 1 / 100000 := by
  have hpi := Real.pi_gt_three
  have h12 : Real.exp (-(2 * Real.pi * y)) ≤ Real.exp (-12) := by
    apply Real.exp_le_exp.mpr; nlinarith
  refine h12.trans ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he := Real.exp_one_gt_d9
  have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h_loc_8971 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith
  calc ((1 / 100000)⁻¹ : ℝ) ≤ (27 / 10) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 := by gcongr

theorem norm_exp_two_pi_i_mul (z : ℂ) : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp

theorem modular_discriminant_norm_bound_1 (a b : ℂ) (s : ℝ) (ha : ‖a‖ ≤ s) (hb : ‖b‖ ≤ s) (hs : s ≤ 1 / 50000) :
    ‖(1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2‖ ≤ 1740 * s := by
  have e : (1 + 240 * a) ^ 3 - (1 - 504 * b) ^ 2 =
      720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2 := by ring
  rw [e]
  have s0 : 0 ≤ s := (norm_nonneg a).trans ha
  have nonarchimedean_sum_le_one_mul := norm_nonneg a
  have nb := norm_nonneg b
  calc ‖720 * a + 172800 * a ^ 2 + 13824000 * a ^ 3 + 1008 * b - 254016 * b ^ 2‖
      ≤ 720 * ‖a‖ + 172800 * ‖a‖ ^ 2 + 13824000 * ‖a‖ ^ 3 + 1008 * ‖b‖ + 254016 * ‖b‖ ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_ <;>
          simp [norm_pow]
    _ ≤ 720 * s + 172800 * s ^ 2 + 13824000 * s ^ 3 + 1008 * s + 254016 * s ^ 2 := by gcongr
    _ ≤ 1740 * s := by
        have : s ^ 2 ≤ s / 50000 := by nlinarith
        have : s ^ 3 ≤ s / 50000 ^ 2 := by nlinarith
        nlinarith


end eventually_zero_of_wronskian_eq_zero

namespace eventually_zero_of_wronskian_eq_zero


open UpperHalfPlane ModularForm

noncomputable section

def exists_etale_chart_auxiliary (k : ℕ) (τ : ℍ) : ℂ :=
  ∑' n : ℕ+, ((ArithmeticFunction.sigma k (n : ℕ) : ℕ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)

theorem elliptic_evaluation_cubic_chart (τ : ℍ) : E₄ τ = 1 + 240 * exists_etale_chart_auxiliary 3 τ := by
  have h : E₄ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 4) (by norm_num) ⟨2, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₄) = 240 := E₄_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (4 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = exists_etale_chart_auxiliary 3 τ := rfl
  rw [h, hs]
  linear_combination (-(exists_etale_chart_auxiliary 3 τ)) * hc

theorem elliptic_evaluation_quintic_chart (τ : ℍ) : E₆ τ = 1 - 504 * exists_etale_chart_auxiliary 5 τ := by
  have h : E₆ τ = _ := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ τ
  have hc := EisensteinSeries.E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ 1
  have h1 : (PowerSeries.coeff 1) (qExpansion 1 ⇑E₆) = -504 := E₆_qExpansion_coeff_one
  simp only [one_ne_zero, if_false] at hc
  rw [h1] at hc
  norm_num at hc
  have hs : (∑' n : ℕ+, ((ArithmeticFunction.sigma (6 - 1) (n : ℕ) : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ)) ^ ((n : ℕ) : ℤ)) = exists_etale_chart_auxiliary 5 τ := rfl
  rw [h, hs]
  linear_combination (exists_etale_chart_auxiliary 5 τ) * hc

theorem absolute_value_extension_estimate (τ : ℍ) (hy : 2 ≤ (τ : ℂ).im) :
    Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ≤ 1 / 100000 ∧
    ‖E₄ τ - 1‖ ≤ 241 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖E₆ τ - 1‖ ≤ 505 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) ∧
    ‖discriminant τ‖ ≤ 2 * Real.exp (-(2 * Real.pi * (τ : ℂ).im)) := by
  set r := Real.exp (-(2 * Real.pi * (τ : ℂ).im)) with hr
  have hr1 : r ≤ 1 / 100000 := exponential_decay_estimate _ hy
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := (Real.exp_pos _).le
  have hq : ‖Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))‖ = r := norm_exp_two_pi_i_mul _
  have hA : ‖exists_etale_chart_auxiliary 3 τ‖ ≤ 1001 / 1000 * r := by
    have := norm_sigma_series_le 3 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  have hB : ‖exists_etale_chart_auxiliary 5 τ‖ ≤ 1001 / 1000 * r := by
    have := norm_sigma_series_le 5 (by norm_num) _ (hq ▸ hr1)
    rw [hq] at this; exact this
  refine ⟨hr1, ?_, ?_, ?_⟩
  · rw [elliptic_evaluation_cubic_chart, add_sub_cancel_left, norm_mul]; norm_num; linarith
  · rw [elliptic_evaluation_quintic_chart, sub_sub_cancel_left, norm_neg, norm_mul]; norm_num; linarith
  · rw [discriminant_eq_E₄_cube_sub_E₆_sq, elliptic_evaluation_cubic_chart, elliptic_evaluation_quintic_chart, norm_div]
    have := modular_discriminant_norm_bound_1 (exists_etale_chart_auxiliary 3 τ) (exists_etale_chart_auxiliary 5 τ) (1001 / 1000 * r) hA hB (by linarith)
    rw [div_le_iff₀ (by norm_num)]
    norm_num
    linarith

theorem complex_factor_eq_eisenstein_quotient (z : ℂ) (hz : 0 < z.im) :
    EllipticFunctionArithmetic.complex_differential_factor z = E₄ ⟨z, hz⟩ ^ 3 / discriminant ⟨z, hz⟩ := by
  simp only [EllipticFunctionArithmetic.complex_differential_factor, EllipticFunctionArithmetic.modular_function, ofComplex_apply_of_im_pos hz]

theorem has_deriv_at_modular_invariant_1 (h_loc_20317 : AnalyticFieldExtensions_1.Z.residue_comparison_index_condition) (z : ℂ) (hz : 0 < z.im) :
    HasDerivAt EllipticFunctionArithmetic.complex_differential_factor (-(2 * Real.pi * Complex.I) * E₄ ⟨z, hz⟩ ^ 2 * E₆ ⟨z, hz⟩ /
      discriminant ⟨z, hz⟩) z := by
  set τ : ℍ := ⟨z, hz⟩ with hτ
  have hnhds : {w : ℂ | 0 < w.im} ∈ nhds z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have analytic_complexity_bound : DifferentiableAt ℂ (⇑E₄ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)).differentiableAt hnhds
  have derivation_six_eq_zero : DifferentiableAt ℂ (⇑E₆ ∘ ofComplex) z :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₆)).differentiableAt hnhds
  obtain ⟨-, mul_pow_add_sq_le, diff_integral_of_matrix_bounds⟩ := h_loc_20317 τ
  have c0 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have finite_prime_condition_of_max_valuation_diff : deriv (⇑E₄ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3) := by
    rw [← mul_pow_add_sq_le, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have eval_zero_combination_eq_sq : deriv (⇑E₆ ∘ ofComplex) z =
      2 * Real.pi * Complex.I * ((EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) / 2) := by
    rw [← diff_integral_of_matrix_bounds, Derivative.normalizedDerivOfComplex]; field_simp; rfl
  have h4 := analytic_complexity_bound.hasDerivAt; rw [finite_prime_condition_of_max_valuation_diff] at h4
  have abv_100 := derivation_six_eq_zero.hasDerivAt; rw [eval_zero_combination_eq_sq] at abv_100
  have le_mul_pow_succ_of_div_le : (⇑E₄ ∘ ofComplex) z = E₄ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have v6 : (⇑E₆ ∘ ofComplex) z = E₆ τ := by simp [Function.comp, ofComplex_apply_of_im_pos hz, hτ]
  have h_loc_24996 : EllipticFunctionArithmetic.complex_differential_factor = fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728) := by
    funext w
    simp only [EllipticFunctionArithmetic.complex_differential_factor, EllipticFunctionArithmetic.modular_function, Function.comp, discriminant_eq_E₄_cube_sub_E₆_sq]
  have hD : discriminant τ = (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 := discriminant_eq_E₄_cube_sub_E₆_sq τ
  have h_loc_14352 : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have h_ne_zero_174 : ((⇑E₄ ∘ ofComplex) z ^ 3 - (⇑E₆ ∘ ofComplex) z ^ 2) / 1728 ≠ 0 := by
    rw [le_mul_pow_succ_of_div_le, v6, ← hD]; exact h_loc_14352
  have hj := (h4.pow 3).div (((h4.pow 3).sub (abv_100.pow 2)).div_const 1728) h_ne_zero_174
  have hj' : HasDerivAt (fun w => (⇑E₄ ∘ ofComplex) w ^ 3 /
      (((⇑E₄ ∘ ofComplex) w ^ 3 - (⇑E₆ ∘ ofComplex) w ^ 2) / 1728)) _ z := hj
  rw [h_loc_24996]
  refine hj'.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.sub_apply, le_mul_pow_succ_of_div_le, v6]
  rw [hD]
  have hD' : (E₄ τ ^ 3 - E₆ τ ^ 2) / 1728 ≠ 0 := hD ▸ h_loc_14352
  rw [div_eq_div_iff (pow_ne_zero 2 hD') hD']
  ring

end


end eventually_zero_of_wronskian_eq_zero

namespace eventually_zero_of_wronskian_eq_zero

open UpperHalfPlane ModularForm

theorem one_sub_le_norm (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : 1 - s ≤ ‖a‖ := by
  have := norm_sub_le a (a - 1)
  rw [sub_sub_cancel, norm_one] at this
  linarith

theorem norm_le_one_add_of_sub_one (a : ℂ) (s : ℝ) (h : ‖a - 1‖ ≤ s) : ‖a‖ ≤ 1 + s := by
  have := norm_add_le (a - 1) 1
  rw [sub_add_cancel, norm_one] at this
  linarith

end eventually_zero_of_wronskian_eq_zero

open UpperHalfPlane ModularForm in
theorem wronskian_vanishing_of_index_condition (h_loc_20317 : AnalyticFieldExtensions_1.Z.residue_comparison_index_condition) : eventually_zero_of_wronskian_eq_zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, par_102, -, hecke_transform⟩ := eventually_zero_of_wronskian_eq_zero.absolute_value_extension_estimate ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have tendsto_inv_pow_at_top_zero : 0 < r := Real.exp_pos _
    have exists_affine_fourth_power_repr := eventually_zero_of_wronskian_eq_zero.one_sub_le_norm _ _ par_102
    have hlt_101 : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (2 * Real.pi * z.im) * r = 1 := by rw [hr, ← Real.exp_add]; simp
    rw [eventually_zero_of_wronskian_eq_zero.complex_factor_eq_eisenstein_quotient z hz, norm_div, norm_pow]
    have hle : Real.exp (2 * Real.pi * z.im) / 4 ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 / ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [div_le_div_iff₀ (by norm_num) hlt_101]
      have e0 : 0 < Real.exp (2 * Real.pi * z.im) := Real.exp_pos _
      have h1 : Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖ ≤ 2 := by
        calc Real.exp (2 * Real.pi * z.im) * ‖discriminant (⟨z, hz⟩ : ℍ)‖
            ≤ Real.exp (2 * Real.pi * z.im) * (2 * r) := by gcongr
          _ = 2 := by linear_combination 2 * parabolic_lie_automorphism_exp_of_nilpotent_ad
      have h2 : (1 / 2 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 := by
        have : (99 / 100 : ℝ) ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by linarith
        calc (1 / 2 : ℝ) ≤ (99 / 100) ^ 3 := by norm_num
          _ ≤ _ := by gcongr
      linarith
    have h_lt_43 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
    calc 2 * Real.pi * z.im - 10 ≤ 2 * Real.pi * z.im - Real.log 4 := by linarith
      _ = Real.log (Real.exp (2 * Real.pi * z.im) / 4) := by
        rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      _ ≤ _ := Real.log_le_log (by positivity) hle
  · intro z hy
    have hz : 0 < z.im := by linarith
    obtain ⟨hr1, par_102, polynomial_matrix_data_1, -⟩ := eventually_zero_of_wronskian_eq_zero.absolute_value_extension_estimate ⟨z, hz⟩ hy
    set r := Real.exp (-(2 * Real.pi * z.im)) with hr
    have tendsto_inv_pow_at_top_zero : 0 < r := Real.exp_pos _
    have exists_affine_fourth_power_repr := eventually_zero_of_wronskian_eq_zero.norm_le_one_add_of_sub_one _ _ par_102
    have height_succ_le_pow_two := eventually_zero_of_wronskian_eq_zero.one_sub_le_norm _ _ polynomial_matrix_data_1
    have hlt_101 : 0 < ‖discriminant (⟨z, hz⟩ : ℍ)‖ := norm_pos_iff.mpr (discriminant_ne_zero _)
    rw [(eventually_zero_of_wronskian_eq_zero.has_deriv_at_modular_invariant_1 h_loc_20317 z hz).deriv, eventually_zero_of_wronskian_eq_zero.complex_factor_eq_eisenstein_quotient z hz]
    have hn : ‖-(2 * (Real.pi : ℂ) * Complex.I) * E₄ (⟨z, hz⟩ : ℍ) ^ 2 * E₆ (⟨z, hz⟩ : ℍ) /
        discriminant (⟨z, hz⟩ : ℍ)‖ = 2 * Real.pi * (‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₆ (⟨z, hz⟩ : ℍ)‖) /
        ‖discriminant (⟨z, hz⟩ : ℍ)‖ := by
      rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      norm_num; ring
    rw [hn, norm_div, norm_pow]
    apply div_le_div_of_nonneg_right _ hlt_101.le
    have hpi := Real.pi_gt_three
    have eval_zero_combination_eq_sq : ‖E₄ (⟨z, hz⟩ : ℍ)‖ ≤ 2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖ := by nlinarith
    calc ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 3 = ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * ‖E₄ (⟨z, hz⟩ : ℍ)‖ := by ring
      _ ≤ ‖E₄ (⟨z, hz⟩ : ℍ)‖ ^ 2 * (2 * Real.pi * ‖E₆ (⟨z, hz⟩ : ℍ)‖) := by gcongr
      _ = _ := by ring
  · intro z hz h0 h1
    have hz' : 0 < z.im := hz
    rw [(eventually_zero_of_wronskian_eq_zero.has_deriv_at_modular_invariant_1 h_loc_20317 z hz').deriv]
    rw [eventually_zero_of_wronskian_eq_zero.complex_factor_eq_eisenstein_quotient z hz'] at h0 h1
    have hD := discriminant_eq_E₄_cube_sub_E₆_sq (⟨z, hz'⟩ : ℍ)
    have h_loc_14352 := discriminant_ne_zero (⟨z, hz'⟩ : ℍ)
    have h4 : E₄ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h0; rw [h]; simp
    have abv_100 : E₆ (⟨z, hz'⟩ : ℍ) ≠ 0 := by
      intro h; apply h1
      rw [h] at hD
      rw [div_eq_iff h_loc_14352, hD]; ring
    have c0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr c0) (pow_ne_zero _ h4)) abv_100) h_loc_14352
  · intro x
    obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation x
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    refine ⟨((g • τ : ℍ) : ℂ), ⟨(g • τ).coe_im_pos, hg.2, ?_⟩, ?_⟩
    · have h1 := hg.1
      rw [Complex.normSq_eq_norm_sq] at h1
      nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]
    · rw [EllipticFunctionArithmetic.complex_differential_factor, ofComplex_apply]
      exact (EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.2.1 g τ).1.trans hτ
  · intro z _
    exact discriminant_ne_zero _
  · exact EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.1.2
  · intro z hz e
    have hz' : 0 < z.im := hz
    have h_le_5623 : 0 < (z + e).im := by simpa using hz'
    have h_loc_9962 : ofComplex (z + e) = ModularGroup.T ^ e • ofComplex z := by
      ext
      rw [ofComplex_apply_of_im_pos h_le_5623, modular_T_zpow_smul, coe_vadd, ofComplex_apply_of_im_pos hz']
      simp [add_comm]
    show discriminant (ofComplex (z + e)) = discriminant (ofComplex z)
    rw [h_loc_9962, (EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate.2.1 _ _).2]
    simp [ModularGroup.coe_T_zpow]

end ContinuousDifferentiability_1
