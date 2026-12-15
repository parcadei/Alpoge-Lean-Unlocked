module

public import P.NegMulErrorBound_M48366

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

open com_125

structure RationalMatrixAlgebraConditions (c : ℕ) (Θ : ℝ) (sc : RationalUltrascale) (h η : ℝ) (M : ℕ) : Prop where
  exists_small_power_specialization : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc
  linear_count_le_log_cube : sc.e ≤ (sc.T ^ c)⁻¹
  prime_estimate_identity : h⁻¹ ≤ sc.τ
  lower_scale_ge : (h * sc.T) ^ c ≤ sc.lo
  bound_trans_eq : (h * sc.T) ^ c ≤ sc.ω.Λ
  valuation_identity : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  thin : sc.ω.complex_realization_condition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
  scale_bounds_1 : sc.Y ≤ 2 * sc.lo
  bound_eq_trans : (h * sc.T) ^ c ≤ sc.G
  power_le_tensor_height : Θ ^ c ≤ sc.T
  cubic_splitting_bound : sc.T ^ c ≤ h
  step_bound : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ Θ ^ (-(c : ℝ))
  scaled_log_sq_le : Real.log sc.T ≤ Θ
  log_scale_bound_1 : Real.log sc.Y ≤ Θ
  log_scale_1 : sc.n * Real.log sc.Y ≤ Θ
  log_bound_6 : sc.T ^ (-(1 / 2 : ℝ)) ≤ η
  power_bound : sc.G ^ c ≤ sc.ω.Λ

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
