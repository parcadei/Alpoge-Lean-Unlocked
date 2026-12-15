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
  ⟨⟨m.M, m.mass, MatrixMeasure.configuration_element m, MatrixMeasure.configuration_subspace_estimate m, MatrixMeasure.configuration_chain_condition m, MatrixMeasure.configuration_element_add m, MatrixMeasure.configuration_chain_compatibility m,
    fun ℓ => MatrixMeasure.pushforward_prime_measure (m.Δ ℓ), MatrixMeasure.configuration_measure_prime_formula m⟩⟩

end Ari_102
