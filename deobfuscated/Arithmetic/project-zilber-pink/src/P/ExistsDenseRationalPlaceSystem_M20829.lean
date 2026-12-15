module

public import P.StableLiftResolutionOfSectionFrames_M44547
public import P.ExistsUniformAdjointResidualBound_M22030
import P.ValuationPowDegreeLeOfTotalDegreeLe_M65951

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102

theorem exists_dense_rational_place_system : ∃ A : DenseRationalPlaceSystem, prime_component_map_sup A ∧ Field.dense_rational_place_system_condition A := by
  obtain ⟨m⟩ := exponent_growth_1
  obtain ⟨m'⟩ := m.projective_measure_model.pointed_field_matrix_relation
  obtain ⟨P⟩ := m'.configuration_measure_data_nonempty
  obtain ⟨Z⟩ := P.full_data_nonempty
  obtain ⟨A, h1, h2⟩ := Z.average_norm_matrix_bound
  exact ⟨A, h1, fun P _ _ _ _ t S => h2 P t S⟩

end com_125
