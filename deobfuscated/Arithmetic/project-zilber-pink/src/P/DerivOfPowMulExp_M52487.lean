import Mathlib
import P.CubicSplittingHeightData_M33870
import P.LieStructureConstants_M62015
import P.ExistsUniformLatticeSumBound_M67446
import P.SummableWeightedZeroOrders_M63569
import P.ComplexPowerDifferenceFormula_M40338
import P.RpowThreeEqCube_M21178
import P.IntegrableExpKernelDiv_M96723
import P.IntegrableVerticalExpKernel_M73716
import P.AnalyticOrderNeTop_M08201

namespace Deduction_1
namespace Core
namespace supported_on

open Complex Filter Topology MeasureTheory

private lemma product_decay_le_sum (P Q R : ℝ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (h_le_5801 : R ≤ P + Q) :
    1 / (P * Q * R) ≤ R ^ (-(7 / 4 : ℝ)) * (P ^ (-(5 / 4 : ℝ)) + Q ^ (-(5 / 4 : ℝ))) := by
  have hP0 : 0 < P := by linarith
  have h_ne_zero_368 : 0 < Q := by linarith
  have hlo_118 : 0 < R := by linarith
  have h_loc_14860 : R ^ (-(7 / 4 : ℝ)) = (R * R ^ (3 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hlo_118.le, show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hlo_118,
      Real.rpow_one]
  have h_loc_3949 : P ^ (-(5 / 4 : ℝ)) = (P * P ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hP0.le, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add hP0,
      Real.rpow_one]
  have h_loc_5960 : Q ^ (-(5 / 4 : ℝ)) = (Q * Q ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg h_ne_zero_368.le, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h_ne_zero_368,
      Real.rpow_one]
  have hu : 0 < R ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hlo_118 _
  have wed_100 : 0 < P ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hw : 0 < Q ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h_ne_zero_368 _
  have h_loc_5737 : R ^ (3 / 4 : ℝ) * P ^ (1 / 4 : ℝ) ≤ P + Q := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (p₁ := R) (p₂ := P)
      (by norm_num) (by norm_num) hlo_118.le hP0.le (by norm_num)
    linarith
  have h_loc_21064 : R ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) ≤ P + Q := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 3 / 4) (w₂ := 1 / 4) (p₁ := R) (p₂ := Q)
      (by norm_num) (by norm_num) hlo_118.le h_ne_zero_368.le (by norm_num)
    linarith
  rw [h_loc_14860, h_loc_3949, h_loc_5960]
  set u := R ^ (3 / 4 : ℝ)
  set v := P ^ (1 / 4 : ℝ)
  set w := Q ^ (1 / 4 : ℝ)
  have key : 1 / (P * Q * R) = 1 / (R * P * (P + Q)) + 1 / (R * Q * (P + Q)) := by
    field_simp
    ring
  rw [key]
  have parabolic_automorphism_of_scale := mul_add (R * u)⁻¹ (P * v)⁻¹ (Q * w)⁻¹
  have h1 : 1 / (R * P * (P + Q)) ≤ (R * u)⁻¹ * (P * v)⁻¹ := by
    rw [← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    calc R * u * (P * v) = R * P * (u * v) := by ring
      _ ≤ R * P * (P + Q) := by gcongr
  have h2 : 1 / (R * Q * (P + Q)) ≤ (R * u)⁻¹ * (Q * w)⁻¹ := by
    rw [← mul_inv, one_div]
    apply inv_anti₀ (by positivity)
    calc R * u * (Q * w) = R * Q * (u * w) := by ring
      _ ≤ R * Q * (P + Q) := by gcongr
  linarith

private lemma shifted_decay_le_sum (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) (t : ℝ) :
    ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)‖ ≤
      12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
        ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ))) := by
  have h_loc_16212 : (2 + (t : ℂ) * I - ρ).re = 3 / 2 := by simp [hρ]; norm_num
  have h_le_4084 : (2 + (t : ℂ) * I - ρ).im = t - ρ.im := by simp
  have h_loc_14828 : ((2 : ℂ) - ρ).re = 3 / 2 := by simp [hρ]; norm_num
  have hB1 : 3 / 2 ≤ ‖2 + (t : ℂ) * I - ρ‖ := h_loc_16212 ▸ re_le_norm _
  have h_loc_10351 : |t - ρ.im| ≤ ‖2 + (t : ℂ) * I - ρ‖ := h_le_4084 ▸ abs_im_le_norm _
  have hD1 : 3 / 2 ≤ ‖(2 : ℂ) - ρ‖ := h_loc_14828 ▸ re_le_norm _
  have hs0 : 2 + (t : ℂ) * I - ρ ≠ 0 := fun h => by rw [h, norm_zero] at hB1; linarith
  have has_matrix_derivative_at_ratio : (2 : ℂ) - ρ ≠ 0 := fun h => by rw [h, norm_zero] at hD1; linarith
  have local_valuation_transfer_of_variable_family : 1 / (2 + (t : ℂ) * I - ρ) - 1 / (2 - ρ) =
      -((t : ℂ) * I) / ((2 + (t : ℂ) * I - ρ) * (2 - ρ)) := by
    field_simp
    ring
  have hnorm : ‖1 / (2 + (t : ℂ) * I - ρ) - 1 / (2 - ρ)‖ =
      |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) := by
    rw [local_valuation_transfer_of_variable_family, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, mul_one]
  have hW := norm_exp_kernel_vertical_le x hx t
  have hA : 0 ≤ x ^ 3 + 9 * x := by positivity
  have hlo_150 : ‖ρ‖ ≤ ‖(2 : ℂ) - ρ‖ + 2 := by
    have h := norm_sub_le (2 : ℂ) (2 - ρ)
    simp only [sub_sub_cancel] at h
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hγ : |ρ.im| ≤ |t| + |t - ρ.im| := by
    have h := abs_sub_abs_le_abs_sub ρ.im t
    rw [abs_sub_comm] at h
    linarith
  have h_le_5801 : 1 + ‖ρ‖ ≤ (1 + |t|) + (1 + |t - ρ.im|) := by
    have h := Complex.norm_le_abs_re_add_abs_im ρ
    rw [hρ] at h
    norm_num at h
    linarith
  have ha : |t| / (1 + t ^ 2) ≤ 2 / (1 + |t|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  have hb : 1 / ‖2 + (t : ℂ) * I - ρ‖ ≤ 2 / (1 + |t - ρ.im|) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  have hd : 1 / ‖(2 : ℂ) - ρ‖ ≤ 3 / (1 + ‖ρ‖) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  rw [norm_mul, hnorm]
  calc |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) * ‖complex_exp_kernel x (2 + t * I)‖
      ≤ |t| / (‖2 + (t : ℂ) * I - ρ‖ * ‖(2 : ℂ) - ρ‖) * ((x ^ 3 + 9 * x) / (1 + t ^ 2)) := by
        gcongr
    _ = (x ^ 3 + 9 * x) * (|t| / (1 + t ^ 2)) * (1 / ‖2 + (t : ℂ) * I - ρ‖) *
          (1 / ‖(2 : ℂ) - ρ‖) := by ring
    _ ≤ (x ^ 3 + 9 * x) * (2 / (1 + |t|)) * (2 / (1 + |t - ρ.im|)) * (3 / (1 + ‖ρ‖)) := by
        gcongr
    _ = 12 * (x ^ 3 + 9 * x) * (1 / ((1 + |t|) * (1 + |t - ρ.im|) * (1 + ‖ρ‖))) := by
        rw [one_div, mul_inv, mul_inv]; ring
    _ ≤ 12 * (x ^ 3 + 9 * x) * ((1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ)))) := by
        gcongr
        exact product_decay_le_sum _ _ _ (by linarith [abs_nonneg t]) (by linarith [abs_nonneg (t - ρ.im)])
          (by linarith [norm_nonneg ρ]) h_le_5801
    _ = _ := by ring

private lemma integrable_tsum_of_summable_integral_norm {ι : Type*} [Countable ι] (f : ι → ℝ → ℂ)
    (hf : ∀ i, Integrable (f i)) (hs : Summable fun i => ∫ t, ‖f i t‖) :
    Integrable (fun t => ∑' i, f i t) := by
  let G : ι → (ℝ →₁[volume] ℂ) := fun i => Integrable.toL1 (f i) (hf i)
  have hG : ∑' i, ‖G i‖ₑ ≠ ⊤ := by
    have : Summable fun i => ‖G i‖₊ := by
      rw [← NNReal.summable_coe]
      simpa [G, coe_nnnorm, L1.norm_of_fun_eq_integral_norm] using hs
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr this
  have h1 := Lp.coeFn_tsum hG
  have h2 : ∀ᵐ t ∂volume, ∀ i, G i t = f i t := ae_all_iff.mpr fun i => (hf i).coeFn_toL1
  refine (L1.integrable_coeFn (∑' i, G i)).congr ?_
  filter_upwards [h1, h2] with t mem_base_of_mem_dvr_localizations height_pair_one
  rw [mem_base_of_mem_dvr_localizations]
  exact tsum_congr height_pair_one

private lemma integrable_regularized_pole_kernel (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    Integrable (fun t : ℝ => (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)) := by
  have h := (integrable_exp_kernel_div x hx ρ hρ).sub ((integrable_vertical_exp_kernel x hx).const_mul (1 / (2 - ρ)))
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.sub_apply]
  ring

private lemma integral_exp_kernel_difference (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re < 2) :
    ∫ t : ℝ, (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I) =
      2 * Real.pi * complex_exp_kernel x ρ := by
  have e : (fun t : ℝ => (1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)) =
      fun t : ℝ => complex_exp_kernel x (2 + t * I) / (2 + t * I - ρ) - 1 / (2 - ρ) * complex_exp_kernel x (2 + t * I) := by
    funext t
    ring
  rw [e, integral_sub (integrable_exp_kernel_div x hx ρ hρ)
    ((integrable_vertical_exp_kernel x hx).const_mul _), integral_const_mul, integral_complex_exp_kernel_eq_zero x hx,
    integral_complex_exp_kernel_div x hx ρ hρ]
  ring

private lemma integrable_one_add_abs_neg_five_fourths : Integrable (fun t : ℝ => (1 + |t|) ^ (-(5 / 4 : ℝ))) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 5 / 4) (by simp; norm_num)
  simpa [Real.norm_eq_abs] using this

private lemma integral_shifted_decay_le (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)‖ ≤
      24 * (x ^ 3 + 9 * x) * (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have h1 := integrable_one_add_abs_neg_five_fourths
  have h2 := h1.comp_sub_right ρ.im
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (1 + |t|) ^ (-(5 / 4 : ℝ))) ρ.im
  calc ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)‖
      ≤ ∫ t : ℝ, 12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((1 + |t|) ^ (-(5 / 4 : ℝ)) + (1 + |t - ρ.im|) ^ (-(5 / 4 : ℝ))) :=
        integral_mono (integrable_regularized_pole_kernel x hx ρ (by rw [hρ]; norm_num)).norm
          ((h1.add h2).const_mul _) (fun t => shifted_decay_le_sum x hx ρ hρ t)
    _ = 12 * (x ^ 3 + 9 * x) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) *
          ((∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) + ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) := by
        rw [integral_const_mul, integral_add h1 h2, hshift]
    _ = _ := by ring

private lemma ne_zero_at_two_of_critical_zeros (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) : F 2 ≠ 0 :=
  fun h => by have := hz 2 h; norm_num at this

private lemma ne_zero_on_two_line (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (t : ℝ) :
    F (2 + t * I) ≠ 0 :=
  fun h => by have := hz _ h; norm_num at this

private lemma integrable_weighted_pole_kernel (F : ℂ → ℂ) (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ)
    (hx : 2 ≤ x) (ρ : {ρ : ℂ // F ρ = 0}) :
    Integrable (fun t : ℝ => (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I))) :=
  (integrable_regularized_pole_kernel x hx ρ (by rw [hz ρ ρ.2]; norm_num)).const_mul _

private lemma summable_integrals_of_pole_norms (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} => ∫ t : ℝ, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I))‖) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun ρ => ?_)
    ((summable_weighted_zero_orders_1 F hF hG 2 (ne_zero_at_two_of_critical_zeros F hz)).mul_left
      (24 * (x ^ 3 + 9 * x) * ∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))))
  have hρ : (ρ : ℂ).re = 1 / 2 := hz ρ ρ.2
  have e : ∀ t : ℝ, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I))‖ =
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
        ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)‖ := fun t => by
    rw [norm_mul, Complex.norm_natCast]
  simp_rw [e]
  rw [integral_const_mul]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
        ∫ t : ℝ, ‖(1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (24 * (x ^ 3 + 9 * x) *
          (∫ t : ℝ, (1 + |t|) ^ (-(5 / 4 : ℝ))) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
        gcongr
        exact integral_shifted_decay_le x hx ρ hρ
    _ = _ := by ring

private lemma deriv_of_pow_mul_exp (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x t : ℝ) :
    logDeriv F (2 + t * I) * complex_exp_kernel x (2 + t * I) = logDeriv F 2 * complex_exp_kernel x (2 + t * I) +
      ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
        ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)) := by
  have h := log_derivative_sub_eq_sum F hF hG (2 + t * I) 2 (ne_zero_on_two_line F hz t) (ne_zero_at_two_of_critical_zeros F hz)
  rw [sub_eq_iff_eq_add'] at h
  rw [h, add_mul, exists_uniform_lattice_sum_bound_1, ← tsum_mul_right]
  congr 1
  exact tsum_congr fun ρ => by ring

private lemma integrable_sum_over_zeros (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => ∑' ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
        ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I))) := by
  have : Countable {ρ : ℂ // F ρ = 0} := (is_admissible_height_set.countable_zero_set F hF 2 (ne_zero_at_two_of_critical_zeros F hz)).to_subtype
  exact integrable_tsum_of_summable_integral_norm _ (integrable_weighted_pole_kernel F hz x hx)
    (summable_integrals_of_pole_norms F hF hG hz x hx)

theorem integrable_log_derivative_kernel (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => logDeriv F (2 + t * I) * complex_exp_kernel x (2 + t * I)) := by
  have h := ((integrable_vertical_exp_kernel x hx).const_mul (logDeriv F 2)).add
    (integrable_sum_over_zeros F hF hG hz x hx)
  refine h.congr (ae_of_all _ fun t => ?_)
  simp only [Pi.add_apply]
  exact (deriv_of_pow_mul_exp F hF hG hz x t).symm

theorem integral_log_derivative_kernel (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complex_exponential_condition F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (x : ℝ) (hx : 2 ≤ x) :
    ∫ t : ℝ, logDeriv F (2 + t * I) * complex_exp_kernel x (2 + t * I) = 2 * Real.pi * exists_uniform_lattice_sum_bound_1 F (complex_exp_kernel x) := by
  have : Countable {ρ : ℂ // F ρ = 0} := (is_admissible_height_set.countable_zero_set F hF 2 (ne_zero_at_two_of_critical_zeros F hz)).to_subtype
  simp_rw [deriv_of_pow_mul_exp F hF hG hz x]
  rw [integral_add ((integrable_vertical_exp_kernel x hx).const_mul _) (integrable_sum_over_zeros F hF hG hz x hx),
    integral_const_mul, integral_complex_exp_kernel_eq_zero x hx, mul_zero, zero_add,
    ← integral_tsum_of_summable_integral_norm (integrable_weighted_pole_kernel F hz x hx)
      (summable_integrals_of_pole_norms F hF hG hz x hx)]
  have e : ∀ ρ : {ρ : ℂ // F ρ = 0}, ∫ t : ℝ, (analyticOrderNatAt F (ρ : ℂ) : ℂ) *
      ((1 / (2 + t * I - ρ) - 1 / (2 - ρ)) * complex_exp_kernel x (2 + t * I)) =
      2 * Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℂ) * complex_exp_kernel x ρ) := fun ρ => by
    rw [integral_const_mul, integral_exp_kernel_difference x hx ρ (by rw [hz ρ ρ.2]; norm_num)]
    ring
  rw [tsum_congr e, tsum_mul_left, exists_uniform_lattice_sum_bound_1]

end supported_on
end Core
end Deduction_1
