module

public import P.UltrascalePowerBounds_M06661

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness

open com_125

theorem ultrascale_power_bounds_mono_1 {ce c c' : ℕ} {B x : ℝ} {sc : RationalUltrascale} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : FiniteEntropy_1.UltrascalePowerBounds ce c' B x sc h) : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.cubic_splitting_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.hundred_le_thirtieth_power, hs.scale_error_le_fourth_pow, hs.prime_estimate_identity, (pow_le_pow_right₀ hT hc).trans hs.scale_pow_le_2,
    (pow_le_pow_right₀ h_loc_16353 hc).trans hs.lower_scale_ge, (pow_le_pow_right₀ h_loc_16353 hc).trans hs.bound_trans_eq, hs.valuation_identity, ?_, hs.scale_bounds_1,
    hs.log_scale_le_3, (pow_le_pow_right₀ h_loc_16353 hc).trans hs.bound_eq_trans, (pow_le_pow_right₀ hG hc).trans hs.growth_pow_le_lambda, hs.eval_fderiv_eq_sum, hs.scale_mul_inv_le_tau⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness
