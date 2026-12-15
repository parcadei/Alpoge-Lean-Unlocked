module
public import P.ModularDiscriminantSurjective_M22973
public import P.ExistsModularActionOfDiscriminantEq_M22939

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem modular_valuation_condition_holds : modular_discriminant_surj_and_orbit_fibers := by
  refine ⟨modular_discriminant_surjective, fun τ₁ τ₂ => ⟨exists_modular_action_of_discriminant_eq, ?_⟩⟩
  rintro ⟨g, rfl⟩
  exact (modular_discriminant_smul g τ₁).symm

end Corollaries_1
