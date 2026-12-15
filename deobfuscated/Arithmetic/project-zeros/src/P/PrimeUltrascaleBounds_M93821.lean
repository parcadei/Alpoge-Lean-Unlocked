module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

structure PrimeUltrascaleBounds (c : ℕ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {Pl h_arg_11590 σ : Type} [Fintype σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  prime_le_scale : (q₀ : ℝ) ≤ sc.T
  weight_sequence_bounds : l + L ≤ g.K
  exp_ceil_log_le : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  concatenate_intervals : ∀ α, nonnegative_function_family_bound m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.is_ball_bound (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendsto_centered_value_log i
  energy_gap_le_perturbed_norm_sq : scale_family_condition e st
  eight_le_level : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  hundred_le_Q : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  measure_family : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  pointwise_pos : ∀ α, Real.log (Q α) ≤ sc.T / 100
  mul_weight_bound : multiplicity_scale_condition e Q (H * (g.β * sc.T) ^ c) 1
  one_le_height_3 : 1 ≤ H
  finite_measure_eq : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end ExtendedRiemannHypothesis_1.BlockNormalForm
