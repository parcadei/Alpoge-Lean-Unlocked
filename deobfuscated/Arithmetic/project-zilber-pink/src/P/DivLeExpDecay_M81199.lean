module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace com_125.Field.Quantitative_1.subspace_bound_condition

theorem scaled_height_error_bound {measure_eq_2 β galois_integral_coordinate nN number_field_pair_height : ℝ} (hT : 100 ≤ measure_eq_2) (hβ : 1 ≤ β) (h_loc_20689 : β ≤ galois_integral_coordinate) (lie_103 : 0 ≤ nN)
    (hN : nN ≤ measure_eq_2 ^ 6) (h_loc_10578 : 0 ≤ number_field_pair_height) (hU : number_field_pair_height ≤ measure_eq_2 ^ 6) :
    measure_eq_2 ^ (-40 : ℤ) * (nN + number_field_pair_height) / 2 + 12 * (β * measure_eq_2 ^ (-140 : ℤ)) / ((measure_eq_2 ^ (-40 : ℤ)) ^ 2 * galois_integral_coordinate) +
      2 * measure_eq_2 ^ (-200 : ℤ) / measure_eq_2 ^ (-40 : ℤ) ≤ measure_eq_2 ^ (-31 : ℤ) := by
  have adj_101 : 0 < measure_eq_2 := by linarith
  have pol_110 : 1 ≤ measure_eq_2 := by linarith
  have eva_108 : measure_eq_2 ≠ 0 := adj_101.ne'
  have h_lt_1089 : 0 < galois_integral_coordinate := by linarith
  have hp : ∀ k : ℤ, 0 < measure_eq_2 ^ k := fun k => zpow_pos adj_101 k
  have h1 : measure_eq_2 ^ (-40 : ℤ) * (nN + number_field_pair_height) / 2 ≤ measure_eq_2 ^ (-34 : ℤ) := by
    have abv_100 : measure_eq_2 ^ (-40 : ℤ) * measure_eq_2 ^ (6 : ℕ) = measure_eq_2 ^ (-34 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ eva_108]; norm_num
    have a := mul_le_mul_of_nonneg_left hN (hp (-40)).le
    have b := mul_le_mul_of_nonneg_left hU (hp (-40)).le
    linarith
  have h2 : 12 * (β * measure_eq_2 ^ (-140 : ℤ)) / ((measure_eq_2 ^ (-40 : ℤ)) ^ 2 * galois_integral_coordinate) ≤ 12 * measure_eq_2 ^ (-60 : ℤ) := by
    have hsq : (measure_eq_2 ^ (-40 : ℤ)) ^ 2 * measure_eq_2 ^ (-60 : ℤ) = measure_eq_2 ^ (-140 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ eva_108]; norm_num
    have hq : 0 < (measure_eq_2 ^ (-40 : ℤ)) ^ 2 * measure_eq_2 ^ (-60 : ℤ) := by
      have := hp (-40); have := hp (-60); positivity
    have hd : 0 < (measure_eq_2 ^ (-40 : ℤ)) ^ 2 * galois_integral_coordinate := by
      have := hp (-40); positivity
    rw [div_le_iff₀ hd, ← hsq]
    have c := mul_le_mul_of_nonneg_left h_loc_20689 hq.le
    nlinarith
  have h3 : 2 * measure_eq_2 ^ (-200 : ℤ) / measure_eq_2 ^ (-40 : ℤ) = 2 * measure_eq_2 ^ (-160 : ℤ) := by
    rw [div_eq_iff (hp _).ne', mul_assoc, ← zpow_add₀ eva_108]; norm_num
  have h_le_2297 : measure_eq_2 ^ (-60 : ℤ) ≤ measure_eq_2 ^ (-34 : ℤ) := zpow_le_zpow_right₀ pol_110 (by norm_num)
  have h_loc_23013 : measure_eq_2 ^ (-160 : ℤ) ≤ measure_eq_2 ^ (-34 : ℤ) := zpow_le_zpow_right₀ pol_110 (by norm_num)
  have h31 : measure_eq_2 ^ (3 : ℕ) * measure_eq_2 ^ (-34 : ℤ) = measure_eq_2 ^ (-31 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ eva_108]; norm_num
  have hc : (100 : ℝ) ^ 3 ≤ measure_eq_2 ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
  have h_lt_190 : (15 : ℝ) ≤ measure_eq_2 ^ 3 := by linarith
  have d := mul_le_mul_of_nonneg_right h_lt_190 (hp (-34)).le
  linarith

theorem div_le_exp_decay {measure_eq_2 η β : ℝ} (hT : 0 < measure_eq_2) (hη : measure_eq_2⁻¹ ≤ η) (h_le_3447 : η ≤ 1) (hβ : 0 ≤ β) :
    β / (2 * measure_eq_2) ≤ (1 - Real.exp (-η)) * β := by
  have hlt_103 : 0 < η := lt_of_lt_of_le (inv_pos.mpr hT) hη
  have hE : 1 + η ≤ Real.exp η := by linarith [Real.add_one_le_exp η]
  have hinv : (Real.exp η)⁻¹ ≤ (1 + η)⁻¹ := inv_anti₀ (by linarith) hE
  have hk : (1 + η)⁻¹ ≤ 1 - η / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have hc : measure_eq_2⁻¹ / 2 ≤ 1 - Real.exp (-η) := by
    rw [Real.exp_neg]; linarith
  have he : β / (2 * measure_eq_2) = (measure_eq_2⁻¹ / 2) * β := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hc hβ

theorem two_mul_zpow_le {measure_eq_2 : ℝ} (hT : 2 ≤ measure_eq_2) : 2 * measure_eq_2 ^ (-31 : ℤ) ≤ measure_eq_2 ^ (-30 : ℤ) := by
  have adj_101 : 0 < measure_eq_2 := by linarith
  have h : measure_eq_2 ^ (-30 : ℤ) = measure_eq_2 ^ (-31 : ℤ) * measure_eq_2 := by
    rw [← zpow_add_one₀ adj_101.ne']; norm_num
  have hp := zpow_pos adj_101 (-31 : ℤ)
  rw [h]; nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition
