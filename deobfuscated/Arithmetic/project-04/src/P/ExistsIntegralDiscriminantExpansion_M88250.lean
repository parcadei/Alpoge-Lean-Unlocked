module
public import P.MatrixFourierTransform_M19468
public import P.QParameterIdentity_M26652

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups Manifold

private lemma mdifferentiable_discriminant : MDiff modular_discriminant :=
  ((ModularFormClass.holo ModularForm.E₄).pow 3).div
    (ModularFormClass.holo CuspForm.discriminant) ModularForm.discriminant_ne_zero

theorem exists_integral_discriminant_expansion :
    ∃ a : ℕ → ℤ, a 0 = 1 ∧ fourier_expansion_condition 1 1 modular_discriminant (fun k => (a k : ℂ)) := by
  obtain ⟨c, hc0, -, hc⟩ := ModularForm.q_parameter_identity
  refine ⟨c, hc0, mdifferentiable_discriminant, fun τ => ?_⟩
  simpa [modular_discriminant, ModularForm.upper_half_plane_value_2] using hc τ

end Corollaries_1
