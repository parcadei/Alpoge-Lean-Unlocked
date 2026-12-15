module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

structure CubicSplittingHeightData (ce c : ℕ) (Θ B x : ℝ) (sc : RationalUltrascale) (h η : ℝ) (σ : Type) [Fintype σ] (q q₁ q₁' q₂ q₃ : ℕ)
    (a b : σ → RootEnumerationCertificate) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  step : UltrascaleParameterBounds c Θ sc h η (Fintype.card σ)
  nat_abs_le_level_bound : (m : ℝ) ≤ sc.n
  r_le : (r : ℝ) ≤ sc.n
  box_parametrization_affine_relations : ∀ α, (a α).AffineRelationSystem m 0 (integer_scale η)
  affine_relations_2 : ∀ α, (b α).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉
  initial_index_nonpos : k₀ ≤ 0
  exp_le_pow_mul_exp : Real.exp (-(k₀ * η)) ≤ Θ
  family_eq : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  second_modulus_mul_time_pow_le : (q₂ : ℝ) * sc.T ^ 10 ≤ q
  modulus_mul_pow_le : (q₁' : ℝ) * sc.T ^ 10 ≤ q₁
  scaled_modulus_le : (q₁' : ℝ) * sc.T ^ 10 ≤ q₂
  mul_tenth_pow_le : (q₃ : ℝ) * sc.T ^ 10 ≤ q₁'
  scale_product_le_third_modulus : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃
  measure_eq_1 : Real.log q ≤ Θ
  one_le_radius : 1 ≤ R
  le_iff_of_bounded_relation : R ≤ Θ
  nonempty : Nonempty σ
  degree_nonneg_of_rank_zero : 0 ≤ D
  d_le_mul : D ≤ h * sc.T
  scale_eq_small_power : WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ)
  offset_nonneg : 0 ≤ o
  valuation_le_one_of_integral_model : o ≤ sc.T ^ (-(6 / 10 : ℝ))
  delta_nonneg_1 : 0 ≤ δ
  hundred_le_u_of_scale_separation : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U
  root_submonoid_le : U ≤ sc.T ^ (1 / 1000 : ℝ) / 2
  delta_nonneg_2 : 0 ≤ δ₁
  error_nonneg_1 : 0 ≤ em
  parameter_nonneg_1 : 0 ≤ h_arg_11968
  nonneg_of_box_bound : 0 ≤ e
  linear_count_le_log_cube : e ≤ 1
  le_hundredth_root : h_arg_11968 ≤ sc.T ^ (1 / 100 : ℝ)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2
