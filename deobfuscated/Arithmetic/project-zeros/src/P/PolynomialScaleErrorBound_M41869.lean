module
public import P.FieldRangeLeOfRatiosGenerate_M97185

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.GaloisAction.RealComparison

theorem polynomial_scale_error_bound {T β a hi measure_parameter e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ measure_parameter) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (measure_parameter + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (measure_parameter + T ^ (-8 : ℤ)) := by
  have adj_101 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with h_loc_21112
  have h_loc_24386 : 0 < X := zpow_pos adj_101 _
  have h_le_1033 : T ^ (-8 : ℤ) = T * X := by
    rw [h_loc_21112, ← zpow_one_add₀ adj_101.ne']; norm_num
  have h_loc_732 : T ^ 9 * X = 1 := by
    rw [h_loc_21112, ← zpow_natCast, ← zpow_add₀ adj_101.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have h_loc_23778 : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt adj_101.le
    nlinarith
  rw [h_le_1033]
  have h1 : hi * a * measure_parameter ≤ a * (β * T ^ 2) * measure_parameter := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_loc_23778 hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have h_le_6386 : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have shifted_commutator_sandwich_eq_zero : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have mul_106 : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [mul_106, h_loc_732, mul_one] at shifted_commutator_sandwich_eq_zero
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

end ExtendedRiemannHypothesis_1.GaloisAction.RealComparison
