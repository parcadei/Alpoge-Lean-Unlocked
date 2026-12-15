module

public import P.ExistsJointModularModel_M32126
import P.IntegralMulSumSubPowEqZero_M39743

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

theorem CommonMeasureFamily.integrable_character_sum (D : CommonMeasureFamily W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) :
    filtration_integrability_condition (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)) :=
  D.filtration_integrability_of_prime_ge_three hγ hE hp
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
