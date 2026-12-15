module
public import Mathlib

@[expose] public section

namespace com_125

open MeasureTheory

theorem monotone_window_estimate {f de : ℝ → ℝ} {n β h H P s ϑ : ℝ} (eq_zero_of_rat_mul_integral : ∀ μ, 0 ≤ f μ) (pairing_neg_left : ∀ μ, f μ ≤ n)
    (hfm : Measurable f) (h_lt_674 : ∀ μ < β, f μ = 0) (hf1 : ∀ μ ∈ Set.Ioc h H, f μ = 1)
    (hde : MonotoneOn de (Set.Ioi 0)) (h_ne_zero_609 : ∀ μ ∈ Set.Ioc 0 H, 0 ≤ de μ ∧ de μ ≤ μ * f μ) (hβ : 0 < β)
    (h_mem_2279 : β ≤ H) (hh : 0 < h) (finite_place_matrix_height : h ≤ H) (hP : 2 ≤ P) (h_le_6846 : 4 * H / P ≤ h) (theta_pos_1 : 0 ≤ ϑ)
    (hs : s = de (H / P) ∨ (s = 0 ∧ de (H / P) ≤ ϑ)) :
    (∫ μ in Set.Ioc 0 (H / P), de μ / μ) - 4 * n * h / P - ϑ * Real.log (H / β) ≤
      (∫ μ in Set.Ioc (4 * h / P) h, min (μ * f μ) s / μ) + (∫ μ in Set.Ioc h H, min μ s / μ) -
        s * Real.log P := by
  have hP0 : 0 < P := by linarith
  have h_ne_zero_173 : 0 < H := lt_of_lt_of_le hh finite_place_matrix_height
  have form_nonneg_of_mem : 0 ≤ n := (eq_zero_of_rat_mul_integral 0).trans (pairing_neg_left 0)
  have h_le_6918 : 0 ≤ ϑ * Real.log (H / β) := mul_nonneg theta_pos_1 (Real.log_nonneg ((one_le_div hβ).2 h_mem_2279))
  set a := H / P with h_arg_1638
  set b := 4 * h / P with h_arg_11181
  have ha0 : 0 < a := div_pos h_ne_zero_173 hP0
  have analytic_polynomial_condition_of_special_linear : 0 < b := div_pos (by linarith) hP0
  have h_loc_20182 : 4 * a ≤ h := by
    have := h_le_6846
    rw [mul_div_assoc] at this
    exact this
  have h_loc_16679 : a ≤ h := by linarith
  have h_mem_2390 : a ≤ H := le_trans h_loc_16679 finite_place_matrix_height
  have h_le_3288 : 4 ≤ P := by
    have h1 := (div_le_iff₀ hP0).1 h_le_6846
    nlinarith [mul_le_mul_of_nonneg_right finite_place_matrix_height hP0.le]
  have h_loc_13085 : b ≤ h := by
    rw [h_arg_11181, div_le_iff₀ hP0]
    nlinarith
  have hnb : 4 * n * h / P = n * b := by rw [h_arg_11181]; ring
  have h_le_5268 : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ ∧ de μ ≤ μ * f μ := fun μ h1 h2 => h_ne_zero_609 μ ⟨h1, h2⟩
  have hmono : ∀ μ ν, 0 < μ → μ ≤ ν → de μ ≤ de ν := fun μ ν h1 h2 =>
    hde (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 (h1.trans_le h2)) h2
  have h_le_2893 : ∀ μ, 0 < μ → μ ≤ H → de μ / μ ≤ n := by
    intro μ h1 h2
    rw [div_le_iff₀ h1]
    nlinarith [(h_le_5268 μ h1 h2).2, pairing_neg_left μ]
  have norm_kernel_descent_nonneg : ∀ μ, 0 < μ → μ ≤ H → 0 ≤ de μ / μ := fun μ h1 h2 =>
    div_nonneg (h_le_5268 μ h1 h2).1 h1.le
  have hs0 : 0 ≤ s := by
    rcases hs with h1 | h1
    · rw [h1]; exact (h_le_5268 a ha0 h_mem_2390).1
    · rw [h1.1]
  have hIq : IntegrableOn (fun μ => de μ / μ) (Set.Ioc 0 H) := by
    refine Integrable.mono' (continuous_const : Continuous fun _ : ℝ => n).integrableOn_Ioc ?_ ?_
    · exact ((aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
        (hde.mono Set.Ioc_subset_Ioi_self)).div aemeasurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_kernel_descent_nonneg μ hμ.1 hμ.2)]
      exact h_le_2893 μ hμ.1 hμ.2
  have h_integrable_65 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ H → IntervalIntegrable (fun μ => de μ / μ) volume u v :=
    fun u v hu huv wed_100 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIq.mono_set (Set.Ioc_subset_Ioc hu wed_100))
  have hIm : IntegrableOn (fun μ => min (μ * f μ) s / μ) (Set.Ioc b h) := by
    refine Measure.integrableOn_of_bounded (M := n) measure_Ioc_lt_top.ne ?_ ?_
    · exact (((measurable_id.mul hfm).min measurable_const).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
      have h0 : 0 < μ := analytic_polynomial_condition_of_special_linear.trans hμ.1
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_min (mul_nonneg h0.le (eq_zero_of_rat_mul_integral μ)) hs0) h0.le),
        div_le_iff₀ h0]
      nlinarith [min_le_left (μ * f μ) s, pairing_neg_left μ]
  have h_measurable_15 : ∀ u v, b ≤ u → u ≤ v → v ≤ h →
      IntervalIntegrable (fun μ => min (μ * f μ) s / μ) volume u v :=
    fun u v hu huv wed_100 => (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
      (hIm.mono_set (Set.Ioc_subset_Ioc hu wed_100))
  have h_loc_2560 : ∀ c u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable (fun μ => c / μ) volume u v := by
    intro c u v hu huv
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div continuousOn_id fun x hx => ?_)
    rw [Set.uIcc_of_le huv] at hx
    exact (hu.trans_le hx.1).ne'
  have h_ne_126 : ∀ c u v : ℝ, 0 < u → u ≤ v → ∫ μ in u..v, c / μ = c * Real.log (v / u) := by
    intro c u v hu huv
    rw [show (fun μ : ℝ => c / μ) = fun μ => c * μ⁻¹ from funext fun μ => div_eq_mul_inv c μ,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hu (hu.trans_le huv)]
  rw [← intervalIntegral.integral_of_le ha0.le, ← intervalIntegral.integral_of_le h_loc_13085,
    ← intervalIntegral.integral_of_le finite_place_matrix_height]
  rcases hs with hsB | ⟨h_ne_zero_1119, h_arg_7134⟩
  ·
    have hsμ : ∀ μ, a ≤ μ → μ ≤ H → s ≤ μ * f μ := fun μ h1 h2 => by
      rw [hsB]; exact (hmono a μ ha0 h1).trans (h_le_5268 μ (ha0.trans_le h1) h2).2
    have h3 : ∫ μ in h..H, min μ s / μ = s * Real.log (H / h) := by
      rw [← h_ne_126 s h H hh finite_place_matrix_height]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun μ hμ => ?_)
      rw [Set.uIoc_of_le finite_place_matrix_height] at hμ
      have h1 := hsμ μ (h_loc_16679.trans hμ.1.le) hμ.2
      rw [hf1 μ hμ, mul_one] at h1
      rw [min_eq_right h1]
    rcases le_or_gt b a with hba | hab
    · have period_matrix_bezout := intervalIntegral.integral_add_adjacent_intervals
        (h_integrable_65 0 b le_rfl analytic_polynomial_condition_of_special_linear.le (hba.trans h_mem_2390)) (h_integrable_65 b a analytic_polynomial_condition_of_special_linear.le hba h_mem_2390)
      have joint_filtration_of_coordinate_dependence_1 := intervalIntegral.integral_add_adjacent_intervals
        (h_measurable_15 b a le_rfl hba h_loc_16679) (h_measurable_15 a h hba h_loc_16679 le_rfl)
      have norm_ratio_le_sq : ∫ μ in (0 : ℝ)..b, de μ / μ ≤ ∫ μ in (0 : ℝ)..b, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo analytic_polynomial_condition_of_special_linear.le (h_integrable_65 0 b le_rfl analytic_polynomial_condition_of_special_linear.le (hba.trans h_mem_2390))
          intervalIntegrable_const fun μ hμ => h_le_2893 μ hμ.1 (hμ.2.le.trans (hba.trans h_mem_2390))
      have le_sq_of_divisibility_and_norm_bound : ∫ μ in b..a, de μ / μ ≤ ∫ μ in b..a, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo hba (h_integrable_65 b a analytic_polynomial_condition_of_special_linear.le hba h_mem_2390) (h_measurable_15 b a le_rfl hba h_loc_16679)
          fun μ hμ => by
            have h0 : 0 < μ := analytic_polynomial_condition_of_special_linear.trans hμ.1
            refine div_le_div_of_nonneg_right (le_min (h_le_5268 μ h0 (hμ.2.le.trans h_mem_2390)).2 ?_) h0.le
            rw [hsB]; exact hmono μ a h0 hμ.2.le
      have valuation_linear_combination_le : ∫ μ in a..h, s / μ ≤ ∫ μ in a..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_loc_16679 (h_loc_2560 s a h ha0 h_loc_16679) (h_measurable_15 a h hba h_loc_16679 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ hμ.1.le (hμ.2.le.trans finite_place_matrix_height)) le_rfl) (ha0.trans hμ.1).le
      have exh_100 : Real.log (h / a) + Real.log (H / h) = Real.log P := by
        rw [← Real.log_mul (div_pos hh ha0).ne' (div_pos h_ne_zero_173 hh).ne']
        congr 1
        rw [h_arg_1638]
        field_simp
      have hc : ∫ μ in (0 : ℝ)..b, n = b * n := by simp
      rw [h_ne_126 s a h ha0 h_loc_16679] at valuation_linear_combination_le
      nlinarith [period_matrix_bezout, joint_filtration_of_coordinate_dependence_1, norm_ratio_le_sq, le_sq_of_divisibility_and_norm_bound, valuation_linear_combination_le, h3, exh_100, hc, hnb, h_le_6918]
    · have norm_ratio_le_sq : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ∫ μ in (0 : ℝ)..a, n :=
        intervalIntegral.integral_mono_on_of_le_Ioo ha0.le (h_integrable_65 0 a le_rfl ha0.le h_mem_2390)
          intervalIntegrable_const fun μ hμ => h_le_2893 μ hμ.1 (hμ.2.le.trans h_mem_2390)
      have valuation_linear_combination_le : ∫ μ in b..h, s / μ ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
        intervalIntegral.integral_mono_on_of_le_Ioo h_loc_13085 (h_loc_2560 s b h analytic_polynomial_condition_of_special_linear h_loc_13085) (h_measurable_15 b h le_rfl h_loc_13085 le_rfl)
          fun μ hμ => div_le_div_of_nonneg_right
            (le_min (hsμ μ (hab.le.trans hμ.1.le) (hμ.2.le.trans finite_place_matrix_height)) le_rfl) (analytic_polynomial_condition_of_special_linear.trans hμ.1).le
      rw [h_ne_126 s b h analytic_polynomial_condition_of_special_linear h_loc_13085] at valuation_linear_combination_le
      have hc : ∫ μ in (0 : ℝ)..a, n = a * n := by simp
      have h_le_1436 : s ≤ n * a := by
        rw [hsB]; nlinarith [(h_le_5268 a ha0 h_mem_2390).2, pairing_neg_left a]
      have exh_100 : Real.log (h / b) + Real.log (H / h) = Real.log P - Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hh analytic_polynomial_condition_of_special_linear).ne' (div_pos h_ne_zero_173 hh).ne',
          ← Real.log_div hP0.ne' (div_pos analytic_polynomial_condition_of_special_linear ha0).ne']
        congr 1
        rw [h_arg_1638, h_arg_11181]
        field_simp
      have hlb : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha0).2 hab.le)
      have shifted_commutator_sandwich_eq_zero : s * Real.log (b / a) ≤ (n * a) * Real.log (b / a) := mul_le_mul_of_nonneg_right h_le_1436 hlb
      have mul_106 : (n * a) * Real.log (b / a) ≤ (n * a) * (b / a - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos analytic_polynomial_condition_of_special_linear ha0)) (mul_nonneg form_nonneg_of_mem ha0.le)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (n * a) * (b / a - 1) = n * b - n * a := by field_simp
      have exists_bounded_automorphy_factor_1 : s * Real.log (h / b) + s * Real.log (H / h) = s * Real.log P - s * Real.log (b / a) := by
        rw [← mul_add, exh_100, mul_sub]
      nlinarith [norm_ratio_le_sq, valuation_linear_combination_le, h3, hc, hnb, h_le_6918, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, exists_bounded_automorphy_factor_1]
  ·
    have hR1 : 0 ≤ ∫ μ in b..h, min (μ * f μ) s / μ :=
      intervalIntegral.integral_nonneg h_loc_13085 fun μ hμ => by
        have h0 : 0 < μ := analytic_polynomial_condition_of_special_linear.trans_le hμ.1
        exact div_nonneg (le_min (mul_nonneg h0.le (eq_zero_of_rat_mul_integral μ)) hs0) h0.le
    have h_le_389 : 0 ≤ ∫ μ in h..H, min μ s / μ :=
      intervalIntegral.integral_nonneg finite_place_matrix_height fun μ hμ => by
        have h0 : 0 < μ := hh.trans_le hμ.1
        exact div_nonneg (le_min h0.le hs0) h0.le
    have house_zero_2 : ∀ u, 0 ≤ u → u ≤ a → u ≤ β → ∫ μ in (0 : ℝ)..u, de μ / μ ≤ 0 := by
      intro u hu hua h_loc_23175
      calc ∫ μ in (0 : ℝ)..u, de μ / μ ≤ ∫ μ in (0 : ℝ)..u, (0 : ℝ) :=
            intervalIntegral.integral_mono_on_of_le_Ioo hu (h_integrable_65 0 u le_rfl hu (hua.trans h_mem_2390))
              intervalIntegrable_const fun μ hμ => by
                have h0 : 0 < μ := hμ.1
                have := (h_le_5268 μ h0 (hμ.2.le.trans (hua.trans h_mem_2390))).2
                rw [h_lt_674 μ (hμ.2.trans_le h_loc_23175), mul_zero] at this
                exact div_nonpos_of_nonpos_of_nonneg this h0.le
        _ = 0 := by simp
    have hL : ∫ μ in (0 : ℝ)..a, de μ / μ ≤ ϑ * Real.log (H / β) := by
      rcases le_or_gt a β with h_loc_16313 | h_mem_1336
      · exact (house_zero_2 a ha0.le le_rfl h_loc_16313).trans h_le_6918
      · have split := intervalIntegral.integral_add_adjacent_intervals
          (h_integrable_65 0 β le_rfl hβ.le (h_mem_1336.le.trans h_mem_2390)) (h_integrable_65 β a hβ.le h_mem_1336.le h_mem_2390)
        have blm_100 : ∫ μ in β..a, de μ / μ ≤ ∫ μ in β..a, ϑ / μ :=
          intervalIntegral.integral_mono_on_of_le_Ioo h_mem_1336.le (h_integrable_65 β a hβ.le h_mem_1336.le h_mem_2390)
            (h_loc_2560 ϑ β a hβ h_mem_1336.le) fun μ hμ => div_le_div_of_nonneg_right
              ((hmono μ a (hβ.trans hμ.1) hμ.2.le).trans h_arg_7134) (hβ.trans hμ.1).le
        rw [h_ne_126 ϑ β a hβ h_mem_1336.le] at blm_100
        have exh_100 : Real.log (a / β) ≤ Real.log (H / β) :=
          Real.log_le_log (div_pos ha0 hβ) (div_le_div_of_nonneg_right h_mem_2390 hβ.le)
        nlinarith [house_zero_2 β hβ.le h_mem_1336.le le_rfl, split, blm_100, mul_le_mul_of_nonneg_left exh_100 theta_pos_1]
    have h4 : 0 ≤ 4 * n * h / P := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) form_nonneg_of_mem) hh.le) hP0.le
    rw [h_ne_zero_1119, zero_mul, sub_zero]
    rw [h_ne_zero_1119] at hR1 h_le_389
    linarith

end com_125
