module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace ExtendedRiemannHypothesis_1.RealRootBounds

theorem pow_mul_inv_pow_le_one {x : ℝ} (hx : 1 ≤ x) {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) : x ^ k * (x ^ m)⁻¹ ≤ 1 := by
  have hm : 0 < x ^ m := pow_pos (by linarith) m
  rw [← div_eq_mul_inv, div_le_one hm]
  exact pow_le_pow_right₀ hx global_bound_of_local_estimates_1

theorem block_evaluation_bound {S D h_arg_3449 G h x I a₀ μ relation_witness_compatible ConstantSectionPresentation c₁ c₂ c₃ c₄ : ℝ} (hh : 1 ≤ h) (hI : 1 ≤ I) (hQ : 0 ≤ h_arg_3449)
    (hx : (99 + 18 * h_arg_3449) ^ 2 ≤ x) (ha₀ : a₀ = h * x) (hμ : μ ≤ h)
    (height_bound_scaled_monomial : relation_witness_compatible + ConstantSectionPresentation ≤ D + I * h + h / x + h / x + 2 * μ) (hc : S - c₁ - c₃ ≤ relation_witness_compatible)
    (hq : h_arg_3449 * (G - c₂) - c₄ ≤ ConstantSectionPresentation) (h₁ : c₁ ≤ 6 * I * h) (h₂ : c₂ ≤ 6 * I * h)
    (h₃₄ : c₃ + c₄ ≤ 22 * I * h) :
    S ≤ D - h_arg_3449 * G + I * a₀ / (3 * Real.sqrt x) := by
  have h_loc_21002 : 0 < 99 + 18 * h_arg_3449 := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hx1 : 1 ≤ x := le_trans (by nlinarith) hx
  have hs : 99 + 18 * h_arg_3449 ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx
    rwa [Real.sqrt_sq h_loc_21002.le] at this
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have he : I * a₀ / (3 * Real.sqrt x) = I * h * Real.sqrt x / 3 := by
    rw [ha₀, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-3 * I * h) * hsq
  have hhx : h / x ≤ h := div_le_self (by linarith) hx1
  have h_loc_1519 : h ≤ I * h := by nlinarith
  have h_le_4952 : 0 ≤ I * h := by positivity
  have rat_norm_inv_two_le_one : h_arg_3449 * c₂ ≤ h_arg_3449 * (6 * I * h) := mul_le_mul_of_nonneg_left h₂ hQ
  have key : I * h * (33 + 6 * h_arg_3449) ≤ I * h * Real.sqrt x / 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hs h_le_4952]
  rw [he]
  linarith

end ExtendedRiemannHypothesis_1.RealRootBounds
