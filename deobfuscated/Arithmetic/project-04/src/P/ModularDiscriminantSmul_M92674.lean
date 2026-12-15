module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem modular_discriminant_smul (g : SL(2, ℤ)) (τ : ℍ) : modular_discriminant (g • τ) = modular_discriminant τ := by
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hE : ModularForm.E₄ (g • τ) = denom g τ ^ (4 : ℤ) * ModularForm.E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg τ
  have hΔ : ModularForm.discriminant (g • τ) = denom g τ ^ (12 : ℤ) * ModularForm.discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hg τ
  have hd : denom g τ ≠ 0 := denom_ne_zero g τ
  have h0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  simp only [modular_discriminant, hE, hΔ]
  field_simp

end Corollaries_1
