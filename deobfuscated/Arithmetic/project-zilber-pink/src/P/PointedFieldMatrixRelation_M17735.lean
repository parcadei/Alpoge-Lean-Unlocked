module

public import P.PullChainAndFiltration_M45710
import P.ExistsBihomogeneousCoordinates_M55900

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
universe u

theorem NormalizedMeasureModel.pointed_field_matrix_relation (m : NormalizedMeasureModel indexed_three_by_three_matrix) : Nonempty (NormalizedMeasureModel prime_measure_index) :=
  open MatrixMeasure in
  ⟨⟨m.M, m.mass, configuration_element m, configuration_subspace_estimate m, configuration_chain_condition m, configuration_element_add m, configuration_chain_compatibility m,
    pushforward_prime_measure ∘ m.Δ, configuration_measure_prime_formula m⟩⟩
end Ari_102
