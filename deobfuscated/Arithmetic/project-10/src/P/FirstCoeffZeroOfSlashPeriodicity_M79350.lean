module
public import P.DiagonalLevelMatrix_M18996
public import P.FirstCoeffZeroOfFractionalPeriod_M53293

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem first_coeff_zero_of_slash_periodicity {M p : ℕ} [NeZero p] (hp : p.Prime)
    (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (hf : has_fourier_coefficients f a)
    (hT : (⇑f ∣[(2 : ℤ)] level_matrix p) ∣[(2 : ℤ)] ModularGroup.T = ⇑f ∣[(2 : ℤ)] level_matrix p) :
    a 1 = 0 := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have h_lt_457 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have dif_105 : (level_matrix p).det.val = p := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, diagonal_level_matrix, Matrix.det_fin_two]
  have aeval_smul_of_homogeneous_2 : ∀ z : ℍ, ((level_matrix p • z : ℍ) : ℂ) = (z : ℂ) / p := fun z ↦ by
    rw [coe_smul_of_det_pos (dif_105 ▸ hpos)]
    simp [num, denom, diagonal_level_matrix]
  have h_loc_6759 : ∀ z : ℍ,
      (⇑f ∣[(2 : ℤ)] level_matrix p) z = f (level_matrix p • z) * (p : ℂ)⁻¹ := fun z ↦ by
    rw [ModularForm.slash_apply, dif_105]
    simp [σ, dif_105, hpos, denom, diagonal_level_matrix]
    field_simp
  have hvadd : ∀ τ : ℍ, f ((((1 : ℤ) : ℝ) / p) +ᵥ τ) = f τ := fun τ ↦ by
    let w : ℍ := ⟨(p : ℂ) * τ, by simpa [hpos] using τ.im_pos⟩
    have e1 : level_matrix p • w = τ := by
      ext
      rw [aeval_smul_of_homogeneous_2]
      simp [w]
      field_simp
    have e2 : level_matrix p • ((1 : ℝ) +ᵥ w) = (((1 : ℤ) : ℝ) / p) +ᵥ τ := by
      ext
      rw [aeval_smul_of_homogeneous_2, coe_vadd, coe_vadd]
      simp [w]
      field_simp
    have h_loc_24193 : denom (ModularGroup.T : GL (Fin 2) ℝ) (w : ℂ) = 1 := by
      rw [ModularGroup.denom_apply]
      simp [ModularGroup.coe_T]
    have h1 := congrFun hT w
    rw [ModularForm.SL_slash_apply, h_loc_6759, h_loc_6759, modular_T_smul, e1, e2] at h1
    rw [h_loc_24193, one_zpow, mul_one] at h1
    exact mul_right_cancel₀ (inv_ne_zero h_lt_457) (by simpa using h1)
  have h₁ := first_coeff_zero_of_fractional_period hp f 1 (by exact_mod_cast hp.not_dvd_one) hvadd
  rw [hf 1] at h₁
  exact_mod_cast h₁

end Corollaries_1
