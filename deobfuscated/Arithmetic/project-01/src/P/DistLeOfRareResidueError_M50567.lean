import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.CompatibleValuationFamily
open Matrix
open SiegelGeometry (DifferentialHeightData)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem local_parameter_one_1 (R : Type) [Ring R] : local_parameter R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem local_parameter_transpose_1 (R : Type) [Ring R] (a : Matrix ι ι ℤ) : local_parameter R aᵀ = (local_parameter R a)ᵀ := by
  ext; simp

theorem presentation_support_restriction (R : Type) [Ring R] (γ : GL ι ℤ) : local_parameter R γ.1 * local_parameter R γ⁻¹.1 = 1 := by
  rw [← local_parameter_mul, Units.mul_inv, local_parameter_one_1]

theorem local_parameter_inv_mul (R : Type) [Ring R] (γ : GL ι ℤ) : local_parameter R γ⁻¹.1 * local_parameter R γ.1 = 1 := by
  rw [← local_parameter_mul, Units.inv_mul, local_parameter_one_1]

theorem local_parameter_mul_inv_cancel (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : local_parameter R γ.1 * (local_parameter R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, presentation_support_restriction, Matrix.one_mul]

theorem transpose_inverse_mul_cancel (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (local_parameter R γ⁻¹.1)ᵀ * ((local_parameter R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, presentation_support_restriction, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (local_parameter ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (local_parameter ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, local_parameter_inv_mul, one_mulVec] using this

def integral_coordinate_matrix_map (L : DerivationEmbeddingInvariance Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι compatible_residues where
  toFun s := local_parameter compatible_residues γ⁻¹.1 * L.ρ s * local_parameter compatible_residues γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact local_parameter_inv_mul compatible_residues γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, local_parameter_mul_inv_cancel]

end TorsionPoints_1.P.CompatibleValuationFamily

open Matrix TorsionPoints_1.P.CompatibleValuationFamily in
theorem TorsionPoints_1.P.dist_le_of_rare_residue_error (torsion_points_modular_matrix_property : TorsionPoints_1.modular_matrix_property_2) : TorsionPoints_1.valuation_reduction_principle := by
  intro Γ ι _ _ _ L χ mem_adjoint_orbit_approximation_1
  obtain ⟨E, hj, ⟨h_mem_1411, hpd⟩, hinv⟩ := mem_adjoint_orbit_approximation_1
  obtain ⟨γ, w, hw⟩ := torsion_points_modular_matrix_property ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1)ᵀ * TorsionPoints_1.local_parameter ℝ (γ.1ᵀ * E * γ.1) =
      (TorsionPoints_1.local_parameter ℝ γ.1)ᵀ * (L.jᵀ * TorsionPoints_1.local_parameter ℝ E) * TorsionPoints_1.local_parameter ℝ γ.1 := by
    rw [TorsionPoints_1.local_parameter_mul, TorsionPoints_1.local_parameter_mul, local_parameter_transpose_1]
    simp only [transpose_mul, Matrix.mul_assoc, transpose_inverse_mul_cancel]
  refine ⟨γ, ⟨TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1, integral_coordinate_matrix_map L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show TorsionPoints_1.local_parameter ℝ γ.1 * (TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1) = L.j * TorsionPoints_1.local_parameter ℝ γ.1
    simp only [Matrix.mul_assoc, local_parameter_mul_inv_cancel]
  · show TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1 * (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1 * L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1) = L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1
    simp only [Matrix.mul_assoc, local_parameter_mul_inv_cancel]
  · show TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j = TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1 * TorsionPoints_1.local_parameter ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, presentation_support_restriction, Matrix.mul_one]
  · show TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1 * L.ρ s = TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1 * L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1 * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1
    simp only [Matrix.mul_assoc, presentation_support_restriction, Matrix.mul_one]
  · show TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1 * (TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, local_parameter_mul_inv_cancel]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, local_parameter_inv_mul]
  · simp only [transpose_mul, transpose_transpose, h_mem_1411, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1)ᵀ * TorsionPoints_1.local_parameter ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1 * L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1)ᵀ * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues (γ.1ᵀ * E * γ.1) *
        (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ⁻¹.1 * L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1) = χ s • TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues (γ.1ᵀ * E * γ.1)
    rw [TorsionPoints_1.local_parameter_mul, TorsionPoints_1.local_parameter_mul, local_parameter_transpose_1]
    simp only [transpose_mul, Matrix.mul_assoc, transpose_inverse_mul_cancel, local_parameter_mul_inv_cancel]
    rw [show (L.ρ s)ᵀ * (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues E * (L.ρ s * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1)) =
      ((L.ρ s)ᵀ * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues E * L.ρ s) * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show SiegelGeometry.DifferentialHeightData _ ((TorsionPoints_1.local_parameter ℝ γ⁻¹.1 * L.j * TorsionPoints_1.local_parameter ℝ γ.1)ᵀ * TorsionPoints_1.local_parameter ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
