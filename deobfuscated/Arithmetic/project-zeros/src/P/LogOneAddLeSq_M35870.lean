module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace com_125.Field.Quantitative_1.subspace_bound_condition.LogarithmicEstimate_1


theorem scaled_error_le_inverse_power {reindexed_coordinate_locus T β Q : ℝ} (hT : 100 ≤ reindexed_coordinate_locus) (h_loc_10516 : T = reindexed_coordinate_locus ^ 30) (hβ : 0 < β) (h_ne_zero_368 : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * reindexed_coordinate_locus ^ (-140 : ℤ) := by
  have exc_101 : 0 < reindexed_coordinate_locus := by linarith
  have h1 : (1 : ℝ) ≤ reindexed_coordinate_locus := by linarith
  have e1 : T ^ (-20 : ℤ) = (reindexed_coordinate_locus ^ 600)⁻¹ := by
    rw [h_loc_10516, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : reindexed_coordinate_locus ^ (-140 : ℤ) = (reindexed_coordinate_locus ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ reindexed_coordinate_locus ^ 30 := h_loc_10516 ▸ hQ
  have h_loc_15676 : (100 : ℝ) ≤ reindexed_coordinate_locus ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * reindexed_coordinate_locus ^ 140 ≤ reindexed_coordinate_locus ^ 600 := by
    have hs : reindexed_coordinate_locus ^ 600 = reindexed_coordinate_locus ^ 30 * reindexed_coordinate_locus ^ 140 * reindexed_coordinate_locus ^ 430 := by ring
    have hp : 0 < reindexed_coordinate_locus ^ 140 := by positivity
    have hp2 : 0 < reindexed_coordinate_locus ^ 30 * reindexed_coordinate_locus ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (reindexed_coordinate_locus ^ 600)⁻¹) = β * (20 * Q / reindexed_coordinate_locus ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem scaled_error_le_inv_pow {reindexed_coordinate_locus T x : ℝ} (hT : 100 ≤ reindexed_coordinate_locus) (h_loc_10516 : T = reindexed_coordinate_locus ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ reindexed_coordinate_locus ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ reindexed_coordinate_locus ^ (-200 : ℤ) := by
  have exc_101 : 0 < reindexed_coordinate_locus := by linarith
  have h1 : (1 : ℝ) ≤ reindexed_coordinate_locus := by linarith
  have e1 : T ^ (-8 : ℤ) = (reindexed_coordinate_locus ^ 240)⁻¹ := by
    rw [h_loc_10516, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : reindexed_coordinate_locus ^ (-200 : ℤ) = (reindexed_coordinate_locus ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ reindexed_coordinate_locus ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ reindexed_coordinate_locus ^ 3 := by
    have abv_100 : reindexed_coordinate_locus ^ 6 = (reindexed_coordinate_locus ^ 3) ^ 2 := by ring
    nlinarith
  have h_loc_15676 : (100 : ℝ) ≤ reindexed_coordinate_locus ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * reindexed_coordinate_locus ^ 200 ≤ reindexed_coordinate_locus ^ 240 := by
    have hs : reindexed_coordinate_locus ^ 240 = reindexed_coordinate_locus ^ 3 * reindexed_coordinate_locus ^ 200 * reindexed_coordinate_locus ^ 37 := by ring
    have hp : 0 < reindexed_coordinate_locus ^ 200 := by positivity
    have hp2 : 0 < reindexed_coordinate_locus ^ 3 * reindexed_coordinate_locus ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem inverse_power_quadratic_estimate {reindexed_coordinate_locus T β galois_integral_coordinate x : ℝ} (hT : 100 ≤ reindexed_coordinate_locus) (h_loc_10516 : T = reindexed_coordinate_locus ^ 30) (hβ : 0 < β) (h_lt_1089 : 0 ≤ galois_integral_coordinate)
    (h_loc_20689 : galois_integral_coordinate ≤ β * reindexed_coordinate_locus ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ reindexed_coordinate_locus ^ 6) :
    reindexed_coordinate_locus ^ (-40 : ℤ) * galois_integral_coordinate * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * reindexed_coordinate_locus ^ (-140 : ℤ) := by
  have exc_101 : 0 < reindexed_coordinate_locus := by linarith
  have h1 : (1 : ℝ) ≤ reindexed_coordinate_locus := by linarith
  have hn := scaled_error_le_inv_pow hT h_loc_10516 hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [h_loc_10516]; positivity
    positivity
  have h_loc_24931 : reindexed_coordinate_locus ^ (-40 : ℤ) = (reindexed_coordinate_locus ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have h_loc_22613 : reindexed_coordinate_locus ^ (-200 : ℤ) = (reindexed_coordinate_locus ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have h_loc_11966 : reindexed_coordinate_locus ^ (-140 : ℤ) = (reindexed_coordinate_locus ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [h_loc_22613] at hn
  rw [h_loc_24931, h_loc_11966]
  calc (reindexed_coordinate_locus ^ 40)⁻¹ * galois_integral_coordinate * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (reindexed_coordinate_locus ^ 40)⁻¹ * (β * reindexed_coordinate_locus ^ 2) * (reindexed_coordinate_locus ^ 200)⁻¹ := by gcongr
    _ = β * (reindexed_coordinate_locus ^ 238)⁻¹ := by field_simp
    _ ≤ β * (reindexed_coordinate_locus ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem log_one_add_le_sq_1 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have adj_101 : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have h_le_83 : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) h_le_83
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos adj_101
    _ ≤ T ^ 2 := by nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition.LogarithmicEstimate_1
