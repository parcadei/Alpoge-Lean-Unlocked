module
public import P.ModularTorsionCoordinate_M25666
public import P.QParameterIdentity_M26652

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem modular_discriminant_integral_expansion : polynomial_valuation_condition_10 := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.q_parameter_identity
  refine ⟨c, hc0, ?_, fun τ => ?_⟩
  · exact ((ModularFormClass.holo ModularForm.E₄).pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  · simpa [pow_one, modular_discriminant, ModularForm.upper_half_plane_value_2] using hc τ

end Corollaries_1
