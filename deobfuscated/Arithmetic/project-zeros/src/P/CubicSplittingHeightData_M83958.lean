module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

structure CubicSplittingHeightData (ce c : ℕ) (Θ B x : ℝ) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀]
    (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ) : Prop where
  exists_normal_closure_valuations : FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h
  step : UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1)))
  beta_condition : 0 < β
  beta_le_one_twentieth : β ≤ 1 / 500
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ 1 / 10000
  one_le_rank : 1 ≤ r
  depth : residue_family_bound η m g
  exists_group_factorization : ∀ α k, scale_index_condition η β k → r ≤ g α k
  initial_index_nonpos : k₀ ≤ 0
  nat_abs_le_level_bound : (m : ℝ) ≤ sc.n
  exp_le_pow_mul_exp : Real.exp (-(k₀ * η)) ≤ Θ
  family_eq : (q₁ : ℝ) * sc.T ^ 10 ≤ q
  scale_product_le_first_modulus : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₁
  measure_eq_1 : Real.log q ≤ Θ
  one_le_radius : 1 ≤ R
  le_iff_of_bounded_relation : R ≤ Θ
  nonempty : Nonempty σ₀
  r_le : (r : ℝ) ≤ sc.n
  scale_eq_small_power : WeightedIrreducibilityBounds = sc.T ^ (1 / 1000 : ℝ)
  degree_nonneg_of_rank_zero : 0 ≤ D
  d_le_mul : D ≤ h * sc.T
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

def box_siegel_family {w : FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] (q₁ : ℕ) [NeZero q₁]
    (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : σ => q)) : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : σ => q) :=
  Inv_100.smul 10 (square_corner_bounds_lift (1 / 10) (fun _ : σ => q₁) y)

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3
