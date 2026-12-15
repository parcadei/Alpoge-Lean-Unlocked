module
public import P.PrimeScale_M40988

@[expose] public section

namespace com_125

open Real MeasureTheory Set

private theorem real_measure_profile_eq_cubic {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    real_measure_profile y = 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : max (1 - y) 0 = 1 - y := max_eq_left (by linarith)
  rw [real_measure_profile, h, div_eq_iff hy.ne']
  ring

private theorem real_measure_profile_of_one_le {y : ℝ} (hy : 1 ≤ y) : real_measure_profile y = 1 / y := by
  have h : max (1 - y) 0 = 0 := max_eq_right (by linarith)
  rw [real_measure_profile, h]
  norm_num

theorem one_le_cubic_of_le_one {y : ℝ} (hy1 : y ≤ 1) : 1 ≤ 4 - 6 * y + 4 * y ^ 2 - y ^ 3 := by
  have h : 0 ≤ (1 - y) * (3 - 3 * y + y ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (y - 3 / 2)])
  nlinarith [h]

theorem real_measure_profile_nonneg_1 {y : ℝ} (hy : 0 < y) : 0 ≤ real_measure_profile y := by
  rcases le_total y 1 with h | h
  · rw [real_measure_profile_eq_cubic hy h]
    linarith [one_le_cubic_of_le_one h]
  · rw [real_measure_profile_of_one_le h]
    positivity

theorem real_measure_profile_le_four_1 {y : ℝ} (hy : 0 < y) : real_measure_profile y ≤ 4 := by
  rcases le_total y 1 with h | h
  · rw [real_measure_profile_eq_cubic hy h]
    have : 0 ≤ y * (6 - 4 * y + y ^ 2) := mul_nonneg hy.le (by nlinarith [sq_nonneg (y - 2)])
    nlinarith [this]
  · rw [real_measure_profile_of_one_le h, div_le_iff₀ (by linarith)]
    linarith

theorem measure_profile_affine_lower_bound {y : ℝ} (hy : 0 < y) : 4 - 6 * y ≤ real_measure_profile y := by
  rcases le_total y 1 with h | h
  · rw [real_measure_profile_eq_cubic hy h]
    nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0 : ℝ) ≤ 4 - y)]
  · rw [real_measure_profile_of_one_le h]
    have : (0 : ℝ) ≤ 1 / y := by positivity
    linarith

theorem real_measure_profile_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ real_measure_profile y := by
  rcases hy.lt_or_eq with h | h
  · exact real_measure_profile_nonneg_1 h
  · subst h
    simp [real_measure_profile]

theorem real_measure_profile_le_four {y : ℝ} (hy : 0 ≤ y) : real_measure_profile y ≤ 4 := by
  rcases hy.lt_or_eq with h | h
  · exact real_measure_profile_le_four_1 h
  · subst h
    simp [real_measure_profile]

theorem measurable_real_measure_profile_1 : Measurable real_measure_profile := by
  show Measurable fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y
  exact (measurable_const.sub (((measurable_const.sub measurable_id).max measurable_const).pow_const 4)).div
    measurable_id

theorem interval_integrable_measure_profile {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable real_measure_profile volume a b := by
  refine (intervalIntegrable_const (c := (4 : ℝ))).mono_fun' measurable_real_measure_profile_1.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
  have hx0 : 0 ≤ x := le_trans (le_min ha hb) hx.1.le
  show ‖real_measure_profile x‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (real_measure_profile_nonneg hx0)]
  exact real_measure_profile_le_four hx0

private theorem prime_scale_on_unit_interval {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    prime_scale_1 y = 4 * y - 3 * y ^ 2 + 4 / 3 * y ^ 3 - y ^ 4 / 4 := by
  have hc : ∫ u in (0 : ℝ)..y, real_measure_profile u = ∫ u in (0 : ℝ)..y, (4 - 6 * u + 4 * u ^ 2 - u ^ 3) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Set.uIoc_of_le hy] at hu
    exact real_measure_profile_eq_cubic hu.1 (hu.2.trans hy1)
  rw [prime_scale_1, hc]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun v : ℝ => 4 * v - 3 * v ^ 2 + 4 / 3 * v ^ 3 - v ^ 4 / 4)
      (4 - 6 * u + 4 * u ^ 2 - u ^ 3) u := by
    intro u _
    have h := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 2 u).const_mul 3)).add
      ((hasDerivAt_pow 3 u).const_mul (4 / 3))).sub ((hasDerivAt_pow 4 u).div_const 4)
    exact h.congr_deriv (by norm_num <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

private theorem prime_scale_of_one_le {y : ℝ} (hy : 1 ≤ y) :
    prime_scale_1 y = 25 / 12 + log y := by
  have hei_103 := interval_integrable_measure_profile (le_refl (0 : ℝ)) zero_le_one
  have h_loc_11266 := interval_integrable_measure_profile zero_le_one (by linarith : (0 : ℝ) ≤ y)
  rw [prime_scale_1, ← intervalIntegral.integral_add_adjacent_intervals hei_103 h_loc_11266]
  have e1 : ∫ u in (0 : ℝ)..1, real_measure_profile u = 25 / 12 := by
    have h := prime_scale_on_unit_interval (y := 1) zero_le_one le_rfl
    rw [prime_scale_1] at h
    rw [h]
    norm_num
  have h_loc_5482 : Set.EqOn real_measure_profile (fun u => 1 / u) (Set.uIcc 1 y) := fun u hu => by
    rw [Set.uIcc_of_le hy] at hu
    exact real_measure_profile_of_one_le hu.1
  rw [e1, intervalIntegral.integral_congr h_loc_5482, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

theorem prime_scale_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ prime_scale_1 y :=
  intervalIntegral.integral_nonneg hy fun u hu => real_measure_profile_nonneg hu.1

theorem prime_scale_le_four_mul {y : ℝ} (hy : 0 ≤ y) : prime_scale_1 y ≤ 4 * y := by
  have h := intervalIntegral.integral_mono_on hy (interval_integrable_measure_profile le_rfl hy)
    (intervalIntegrable_const (c := (4 : ℝ))) fun u hu => real_measure_profile_le_four hu.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  rw [prime_scale_1]
  linarith

theorem prime_scale_le_log {y : ℝ} (hy : 0 < y) : prime_scale_1 y ≤ 4 + max (log y) 0 := by
  rcases le_total y 1 with h | h
  · rw [prime_scale_on_unit_interval hy.le h]
    have : 0 ≤ y ^ 2 * (3 - 4 / 3 * y + y ^ 2 / 4) := mul_nonneg (sq_nonneg y) (by nlinarith)
    nlinarith [le_max_right (log y) 0, this]
  · rw [prime_scale_of_one_le h]
    linarith [le_max_left (log y) 0]

theorem has_deriv_at_prime_scale_1 {y : ℝ} (hy : 0 < y) :
    HasDerivAt prime_scale_1 (real_measure_profile y) y := by
  have hc : ContinuousAt real_measure_profile y := by
    show ContinuousAt (fun y : ℝ => (1 - (max (1 - y) 0) ^ 4) / y) y
    exact ((continuous_const.sub (((continuous_const.sub continuous_id).max continuous_const).pow 4))).continuousAt.div
      continuousAt_id hy.ne'
  exact intervalIntegral.integral_hasDerivAt_right (interval_integrable_measure_profile le_rfl hy.le)
    measurable_real_measure_profile_1.aestronglyMeasurable.stronglyMeasurableAtFilter hc

theorem normalized_prime_scale_log_lipschitz {y₀ y₁ : ℝ} (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    |prime_scale_1 y₁ / y₁ - prime_scale_1 y₀ / y₀| ≤ 8 * |log (y₁ / y₀)| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s => prime_scale_1 (exp s) * exp (-s))
      (real_measure_profile (exp t) - prime_scale_1 (exp t) * exp (-t)) t := by
    intro t
    have h1 := (has_deriv_at_prime_scale_1 (exp_pos t)).comp t (hasDerivAt_exp t)
    have h2 := (hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
    have d : real_measure_profile (exp t) * exp t * exp (-t) + prime_scale_1 (exp t) * (exp (-t) * -1) =
        real_measure_profile (exp t) - prime_scale_1 (exp t) * exp (-t) := by
      linear_combination real_measure_profile (exp t) * e
    exact (h1.mul h2).congr_deriv d
  have hb : ∀ t : ℝ, ‖real_measure_profile (exp t) - prime_scale_1 (exp t) * exp (-t)‖ ≤ 4 := by
    intro t
    have symmetric_shear_conjugation := real_measure_profile_nonneg_1 (exp_pos t)
    have level_subgroup_of_matrix_and_polynomial := real_measure_profile_le_four_1 (exp_pos t)
    have com_109 : 0 ≤ prime_scale_1 (exp t) * exp (-t) :=
      mul_nonneg (prime_scale_nonneg (exp_pos t).le) (exp_pos _).le
    have scaled_product_le_scaled_sq : prime_scale_1 (exp t) * exp (-t) ≤ 4 := by
      have e : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
      calc prime_scale_1 (exp t) * exp (-t) ≤ 4 * exp t * exp (-t) :=
            mul_le_mul_of_nonneg_right (prime_scale_le_four_mul (exp_pos t).le) (exp_pos _).le
        _ = 4 := by rw [mul_assoc, e, mul_one]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have key := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) (Set.mem_univ (log y₀)) (Set.mem_univ (log y₁))
  simp only [exp_neg, exp_log hy₀, exp_log hy₁, Real.norm_eq_abs] at key
  rw [log_div hy₁.ne' hy₀.ne', div_eq_mul_inv, div_eq_mul_inv]
  linarith [abs_nonneg (log y₁ - log y₀)]

end com_125
