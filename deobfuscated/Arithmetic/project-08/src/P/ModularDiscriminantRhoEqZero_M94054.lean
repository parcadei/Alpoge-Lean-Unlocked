module
public import P.ModularTorsionCoordinate_M25666
public import P.HasDerivAtModularJ_M27299

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem eisenstein_four_rho : ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
  set g : SL(2, ℤ) := ModularGroup.S * ModularGroup.T with h_arg_10410
  have hg : (g : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨g, rfl⟩
  have hfix : g • UpperHalfPlane.ρ = UpperHalfPlane.ρ :=
    ModularGroup.stabilizer_ρ.mpr (by simp [h_arg_10410])
  have hE : ModularForm.E₄ (g • UpperHalfPlane.ρ) =
      denom g UpperHalfPlane.ρ ^ (4 : ℤ) * ModularForm.E₄ UpperHalfPlane.ρ :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hg UpperHalfPlane.ρ
  have hd : denom g UpperHalfPlane.ρ = (UpperHalfPlane.ρ : ℂ) + 1 := by
    simp [h_arg_10410, denom, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hfix, hd] at hE
  have eva_108 : (UpperHalfPlane.ρ : ℂ) + 2 ≠ 0 := by
    intro h
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
    simp [UpperHalfPlane.ρ] at has_fderiv_at_im_of_has_deriv_at
  have h2 : ((UpperHalfPlane.ρ : ℂ) + 2) * ModularForm.E₄ UpperHalfPlane.ρ = 0 := by
    simp only [zpow_ofNat] at hE
    linear_combination hE + ModularForm.E₄ UpperHalfPlane.ρ *
      ((UpperHalfPlane.ρ : ℂ) ^ 2 + 3 * UpperHalfPlane.ρ + 2) * UpperHalfPlane.ρ_sq
  exact (mul_eq_zero.mp h2).resolve_left eva_108

private theorem eisenstein_six_i : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have hg : ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have hfix : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
    ModularGroup.stabilizer_I.mpr (by simp)
  have hE : ModularForm.E₆ (ModularGroup.S • UpperHalfPlane.I) =
      denom ModularGroup.S UpperHalfPlane.I ^ (6 : ℤ) * ModularForm.E₆ UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ hg UpperHalfPlane.I
  have hd : denom ModularGroup.S UpperHalfPlane.I = Complex.I := by
    simp [denom, ModularGroup.coe_S]
  rw [hfix, hd] at hE
  have h2 : (2 : ℂ) * ModularForm.E₆ UpperHalfPlane.I = 0 := by
    simp only [zpow_ofNat] at hE
    linear_combination hE + ModularForm.E₆ UpperHalfPlane.I *
      (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem modular_discriminant_rho_eq_zero : modular_discriminant UpperHalfPlane.ρ = 0 := by
  simp [modular_discriminant, eisenstein_four_rho]

theorem modular_discriminant_at_i : modular_discriminant UpperHalfPlane.I = 1728 := by
  have h := j_sub_exceptional_value UpperHalfPlane.I
  rw [eisenstein_six_i] at h
  simpa [sub_eq_zero] using h

end Corollaries_1
