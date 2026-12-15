module

public import P.ConfigurationMeasureDataNonempty_M42833
public import P.InvariantPairApproximation_M45230

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

def prime_measure_function_condition (f : prime_measure_space_type prime_measure_index) : Prop :=
  ∀ {m : ℕ} (c : DisjointPrimeBlocks m) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (x : κ → Fin m → configuration_space prime_measure_index) (β : κ → ℝ), integer_matrix_condition_4 v → (∀ i j, (x i j).FiniteLeftContinuousFiltration (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => configuration_space.combine_configurations (List.ofFn (x i)), β⟩

structure Full_1 extends ConfigurationMeasureData where
  normal : ∀ x x' : configuration_space prime_measure_index, x.EventualResidueModel → x'.EventualResidueModel → ∃ p q r, ∀ a b,
    Fin_101.eta_100 (M := M) ((F x).step a ⊓ (F x').step b) = local_factor p q r a b
  finite_matrix_condition_63 : prime_measure_function_condition J
  prime_matrix_condition_21 : ∀ ℓ, ℓ.Prime → prime_measure_function_condition (Δ ℓ)

namespace ConfigurationMeasureData
variable (P : ConfigurationMeasureData) (W : ℕ → PositiveUnitWeights) (𝒰 : Ultrafilter ℕ)
def prime_measure_sequence_condition (J : prime_measure_space_type prime_measure_index) (Δ : ℕ → prime_measure_space_type prime_measure_index) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : DerivationEmbeddingInvariance prime_measure_index ρ κ), s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel →
    Tendsto (fun i => P.J (s.transform_theta_relations (W i).exists_ball_eventually_regular)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ : ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.transform_theta_relations (W i).exists_ball_eventually_regular)) 𝒰 (𝓝 (Δ ℓ s))
end ConfigurationMeasureData

end Ari_102
