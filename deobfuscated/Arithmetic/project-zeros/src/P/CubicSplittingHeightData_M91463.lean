module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

structure CubicSplittingHeightData (ce c : ℕ) (Θ B x : ℝ) (sc : RationalUltrascale) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] (N' eq eq₂ q₃ : ℕ)
    (k₀ : ℤ) (a b : σ → RootEnumerationCertificate) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  n_eq : sc.n = n
  step : UltrascaleParameterBounds c Θ sc h η (Fintype.card σ)
  eight_le_level : Θ ^ 25 ≤ N'
  period_index_le_exp : (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  log_cost_le_time_sq : N' * D ≤ h * sc.T / 2
  nat_abs_le_level_bound : (m : ℝ) ≤ n
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ 1 / 10000
  box_parametrization_affine_relations : ∀ α, (a α).AffineRelationSystem m 0 (integer_scale η)
  affine_relations_2 : ∀ α, (b α).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉
  initial_index_nonpos : k₀ ≤ 0
  log_growth_le : c * Real.log (h * sc.T) ≤ n
  volume_le_secondary_pow : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂
  eta_le_inv_log_cube : η ≤ (eq * Real.log 2) ^ (-3 : ℝ)
  exp_le_pow_mul_exp : Real.exp (-(k₀ * η)) ≤ Θ
  secondary_pow_mul_le_main : ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq
  scaled_pow_le_dyadic : (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂
  scale_product_le_third_modulus : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃
  measure_eq_1 : eq * Real.log 2 ≤ Θ
  one_le_radius : 1 ≤ R
  le_iff_of_bounded_relation : R ≤ Θ
  nonempty : Nonempty σ
  r_le : (r : ℝ) ≤ sc.n
  scale_eq_small_power : WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ)
  degree_nonneg_of_rank_zero : 0 ≤ D
  d_le_mul : D ≤ h * sc.T
  nonneg_of_box_bound : 0 ≤ e
  linear_count_le_log_cube : e ≤ 1 / 2
  offset_nonneg : 0 ≤ o
  valuation_le_one_of_integral_model : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  delta_nonneg_1 : 0 ≤ δ
  hundred_le_u_of_scale_separation : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  root_submonoid_le : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  delta_nonneg_2 : 0 ≤ δ₁
  error_nonneg_1 : 0 ≤ em
  parameter_nonneg_1 : 0 ≤ h_arg_11968
  le_hundredth_root : h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteScaleEstimates
