module

public import P.SmoothCenterResolutionWithNormalizedGa_M18687
import P.FilterCondition_M91195
import P.Core_M51285
import P.ExistsAlgClosedValuationExtension_M27266
import P.ExistsJoinPreservingPlaceSystem_M67195
import P.ExistsUniformBoxBounds_M62211
import P.NonemptySubspaceDegree_M55384

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125
open Ari_102

theorem exponent_growth_1 : Ari_102.exponent_growth_condition :=
  let ⟨c⟩ := Ari_102.PolynomialEliminationData.filter_condition.nonempty_closed_flat_family
  Ari_102.FiniteConfigurations.lifted_constraint_subspace c

theorem exists_exact_ideal_order : ∃ A : DenseRationalPlaceSystem, prime_component_map_sup A := by
  obtain ⟨m⟩ := exponent_growth_1
  obtain ⟨m'⟩ := m.projective_measure_model.pointed_field_matrix_relation
  obtain ⟨P⟩ := m'.configuration_measure_data_nonempty
  obtain ⟨Z⟩ := P.full_data_nonempty
  exact Z.exists_join_preserving_place_system

theorem prime_interval_and_elimination_data_iff : pri_102 :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.meromorphic_data, h.eta_pos, h.eta_lt_quarter, h.measure_condition_eq, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem smooth_resolution_of_uniform_box_bounds (exists_bihomogeneous_coordinates : ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A), d.UniformBoxBounds 2000) : SmoothCenterResolutionWithNormalizedGap :=
  ⟨exists_exact_ideal_order, Ari_102.nonempty_subspace_degree, exists_bihomogeneous_coordinates, prime_interval_and_elimination_data_iff⟩

theorem stable_lift_resolution_of_section_frames : SmoothCenterResolutionWithNormalizedGap := smooth_resolution_of_uniform_box_bounds com_125.EquivariantRadialContraction.exists_uniform_box_bounds

end com_125
