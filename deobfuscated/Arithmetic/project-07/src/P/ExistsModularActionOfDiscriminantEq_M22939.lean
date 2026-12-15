module
public import P.ScaledPeriodGTwoEqEisenstein_M84541
public import P.LatticeEqOfInvariantsEq_M15992
public import P.EisensteinScaling_M73913
public import P.ExistsModularTransformOfEqualLattices_M78006

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem exists_modular_action_of_discriminant_eq {τ₁ τ₂ : ℍ} (h : modular_discriminant τ₁ = modular_discriminant τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨μ, hμ, h₄, h₆⟩ := eisenstein_scaling h
  have hν : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  refine exists_modular_transform_of_equal_lattices hν (lattice_eq_of_invariants_eq ?_ ?_)
  · rw [scaled_period_g_two_eq_eisenstein, scaled_period_g_two_eq_eisenstein, h₄]
    field_simp
  · rw [scaled_period_g_three_eq_eisenstein, scaled_period_g_three_eq_eisenstein, h₆]
    field_simp

end Corollaries_1
