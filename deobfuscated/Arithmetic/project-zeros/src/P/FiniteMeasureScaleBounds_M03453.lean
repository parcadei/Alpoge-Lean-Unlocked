module
public import P.CoordinatesOfWeightOperator_M75473
public import P.ResidueConditionMono_M52460

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

structure FiniteMeasureScaleBounds (c : ℕ) (Θ : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ]
    [DecidableEq Φ] (k₀ : ℤ) (z lo U h_arg_10194 US zc δ δ₁ o e Λ : ℝ) : Prop where
  env : ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card (AdmissibleScale Φ β r))
  weight_coordinate_le_theta : (coordinates_of_weight_operator β r : ℝ) ≤ Θ
  valuation_bound_of_transcendental_ratio : z ≤ Θ
  exp_le_pow_mul_exp : Real.exp (-(k₀ * η)) ≤ Θ
  one_div_beta_le : 1 / β ≤ Θ
  r_le : r ≤ sc.n
  exists_uniform_prime_thresholds : ScaledFiltrationCompatibility.finite_ball_condition w sc h η r k₀ (integer_threshold η) h_arg_10194 US zc
  threshold_le_lo : h_arg_10194 ≤ lo
  threshold_le_root : h_arg_10194 ≤ sc.T ^ (1 / 2000 : ℝ)
  log_margin_le : U + 30 * Real.log sc.T ≤ US
  small_scale_le : US ≤ sc.T ^ (1 / 1000 : ℝ)
  hundred_le_u_of_scale_separation : z + 20 * Real.log sc.T + sc.T ^ (1 / 2000 : ℝ) ≤ U
  log_le_log_mul_right : Real.log h ≤ sc.T ^ (1 / 4000 : ℝ)
  scale_error_le_2 : h_arg_10194 + 2 * sc.T ^ (1 / 4000 : ℝ) + 40 * Real.log sc.T ≤ US
  card_le : (Fintype.card (AdmissibleScale Φ β r) : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ)
  threshold_le_theta_sq : h_arg_10194 ≤ Θ ^ 2
  delta_nonneg_1 : 0 ≤ δ
  delta_nonneg_2 : 0 ≤ δ₁
  offset_nonneg : 0 ≤ o
  nonneg_of_box_bound : 0 ≤ e
  lambda_nonneg : 0 ≤ Λ

theorem FiniteMeasureScaleBounds.mono {c c' : ℕ} {Θ : ℝ} {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {z lo U h_arg_10194 US zc δ δ₁ o e Λ : ℝ} (hc : c ≤ c')
    (hR : FiniteMeasureScaleBounds c' Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ) :
    FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc δ δ₁ o e Λ :=
  { hR with env := ScaledFiltrationCompatibility.RationalMatrixAlgebraConditions.mono hc hR.env }

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
