module

public import P.Core_M31343

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

structure ConfigurationMeasureData where
  J : prime_measure_space_type prime_measure_index
  Δ : ℕ → prime_measure_space_type prime_measure_index
  M : Fin_101.{0} ℚ
  F : configuration_space prime_measure_index → M.F
  model : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ
  rep : SubmoduleLimitModel configuration_space.EventualResidueModel J M F
  gen : ∀ (ι : Type) [Fintype ι], M.SubspaceDivisorData (configuration_submodules configuration_space.EventualResidueModel F) ι = Set.univ
  prod : configuration_measure_condition_1 configuration_space.EventualResidueModel F
  add : ∀ I I' (x x' : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x
  dist_lift_eq : ∀ (ϱ : ℝ≥0) I (x x' : configuration_space prime_measure_index), x.FiniteLeftContinuousFiltration I → x'.FiniteLeftContinuousFiltration I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')

def NormalizedMeasureModel.normalized_measure_condition (m : NormalizedMeasureModel prime_measure_index) (J : prime_measure_space_type prime_measure_index) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ) (I : Finset prime_measure_index),
    s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel → s.power_series_evaluation_condition I →
      Tendsto (fun ϱ : ℝ => configuration_measure m.F (s.transform_theta_relations (configuration_space.lift ϱ I))) atTop (𝓝 (J s))

end Ari_102
