module
public import P.ResidueDerivationData_M92805

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.FiniteEntropy_1
open com_125

structure UltrascalePowerBounds (ce c : ℕ) (B x : ℝ) (sc : RationalUltrascale) (h : ℝ) : Prop where
  hundred_le_thirtieth_power : x ^ c ≤ sc.T
  scale_error_le_fourth_pow : sc.n ≤ ⌈x⌉₊
  prime_estimate_identity : h⁻¹ ≤ sc.τ
  scale_pow_le_2 : sc.T ^ c ≤ h
  lower_scale_ge : (h * sc.T) ^ c ≤ sc.lo
  bound_trans_eq : (h * sc.T) ^ c ≤ sc.ω.Λ
  valuation_identity : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  scale_bounds_1 : sc.Y ≤ 2 * sc.lo
  log_scale_le_3 : Real.log sc.Y ≤ B * Real.log x
  bound_eq_trans : (h * sc.T) ^ c ≤ sc.G
  growth_pow_le_lambda : sc.G ^ c ≤ sc.ω.Λ
  eval_fderiv_eq_sum : sc.e = (sc.T ^ ce)⁻¹
  scale_mul_inv_le_tau : sc.T * h⁻¹ ≤ sc.τ

end ExtendedRiemannHypothesis_1.FiniteEntropy_1
