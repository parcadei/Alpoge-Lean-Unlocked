module

public import P.TendstoCenteredValueLog_M46990
public import P.Core_M77016

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

section PeriodUniformization
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (R : UltrafilterScale) (lam : ℕ → ℕ)

structure SmallRangeSequence (y : ℕ → A.M.F) : Prop where
  fin : ∀ i, A.type_a_weight_parity_condition (y i)
  range : ∃ ρ : ℕ → ℕ, (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i)) ∧
    (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)
  mean : (fun i => (y i).mul_volume_ball_le_lintegral_of_circle_average) =o[(R.U : Filter ℕ)] fun i => (lam i : ℝ)
  height : (fun i => d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (lam i : ℝ) ^ 2 * R.J i
abbrev root_coroot_span (A : DenseRationalPlaceSystem) := pointed_metric_ultralimit R.U (fun _ => A.M.F) (fun _ => 0) fun i => 1 / (lam i : ℝ)
def SubmoduleLimitModel (y : ℕ → A.M.F) (x : root_coroot_span R lam A) : Prop := SmallRangeSequence d R lam y ∧ ∃ h, x = SeparationQuotient.mk ⟨y, h⟩
def DifferentialComparisonFamily (a : ℝ≥0) : Set (root_coroot_span R lam A) :=
  {x | ∃ y, SubmoduleLimitModel d R lam y x ∧ ∀ᶠ i in (R.U : Filter ℕ), weighted_atlas_transform.is_bounded_integral_filtration (y i) ⌈(a : ℝ) * lam i⌉₊}
def SublatticeShiftAndTailConditions : Set (root_coroot_span R lam A) := {x | ∃ y, SubmoduleLimitModel d R lam y x} ∩ closure (⋃ a, DifferentialComparisonFamily d R lam a)
noncomputable def prime_measure_value (x : root_coroot_span R lam A) : ℝ :=
  sInf {r | ∃ y, SubmoduleLimitModel d R lam y x ∧ r = exists_pointwise_ultrafilter_limit R.U fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)}
def LocalPolynomialReduction (x : root_coroot_span R lam A) (w : ∀ p : ℕ × Nat.Primes, (A.res p.2).M.F) : Prop :=
  ∃ y, SubmoduleLimitModel d R lam y x ∧ (fun p => dist (A.map_105 p.2 (y p.1)) (w p)) =o[R.prime_scale_filter] fun p => (lam p.1 : ℝ)
end PeriodUniformization

structure ResidueDerivationData (R : UltrafilterScale) where
  A : DenseRationalPlaceSystem
  d : SubspaceDegree A
  c₀ : ℝ
  hA : d.UniformBoxBounds c₀
  lam : ℕ → ℕ
  tendsto_lambda_at_top_1 : Tendsto lam atTop atTop
  scale_product_le_lambda : ∀ᶠ i in atTop, Real.log (R.J i) ≤ lam i
  bounded_basis_of_large_gap : ∀ᶠ i in atTop, (lam i : ℝ) ≤ R.J i ^ (1 / 20 : ℝ)
  κ : ℝ
  κ₁ : ℝ
  quadratic_bound : 0 < κ
  valuation_specialization_of_integral_generator : ℕ → ℝ
  residue_eq_3 : ℕ → ℝ
  limit_value : Tendsto (fun i => valuation_specialization_of_integral_generator i / (lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 κ)
  prime_residue_compatibility_4 : Tendsto (fun i => residue_eq_3 i / lam i) (R.U : Filter ℕ) (𝓝 κ₁)
  ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (A.res p.2) R.n
  moment_bounds_of_normalization : ∀ᶠ p in R.prime_scale_filter, IndependentSumAdditivity (ζ p) (valuation_specialization_of_integral_generator p.1) (residue_eq_3 p.1) (lam p.1)
  stable_lift_of_fibre_and_high : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin R.n → ℝ≥0) (k : ℕ) (ε : ℝ), α ≠ γ →
    weight_vector_condition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < ε →
    ∀ᶠ p in R.prime_scale_filter, independent_sum_pair_condition (ζ p) (valuation_specialization_of_integral_generator p.1) α γ a k (ε * (lam p.1 : ℝ) ^ 2)
  lift : ∀ z, R.max_valuation_eq_pow_mul_max_valuation z → ∀ j : Fin R.n, ∃ (L : prime_residue_family) (y : ℕ → A.M.F) (E : _), R.locus_weight_bound L z ∧ SmallRangeSequence d R lam y ∧
    exists_pointwise_ultrafilter_limit R.U (fun i => d.D (y i) / ((lam i : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.hom_100 z ∧ R.prime_power_residue_family_condition (fun _ : Unit => L) E ∧
    (fun p => dist (A.map_105 p.2 (y p.1)) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter] fun p => (lam p.1 : ℝ)

end Ari_102.number_field_zeta_condition
