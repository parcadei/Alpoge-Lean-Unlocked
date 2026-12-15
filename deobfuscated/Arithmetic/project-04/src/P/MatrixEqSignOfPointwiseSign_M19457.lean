module
public import P.WeierstrassPeriodData_M22421
import P.CombinedArithmeticConditions_M53852
import P.UpperHalfPlaneValueNeZero_M00703

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

theorem matrix_eq_sign_of_pointwise_sign {T : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, T.mulVec v = v ∨ T.mulVec v = -v) : T = 1 ∨ T = -1 := by
  have frame_sub_ne_zero : T 1 0 = 0 := by
    rcases h ![1, 0] with h0 | h0 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h0 1
  have h_loc_17818 : T 0 1 = 0 := by
    rcases h ![0, 1] with h1 | h1 <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h1 0
  rcases h ![1, 1] with h2 | h2
  · left
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_sub_ne_zero, h_loc_17818] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, frame_sub_ne_zero, h_loc_17818]
  · right
    have a := congrFun h2 0
    have b := congrFun h2 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_sub_ne_zero, h_loc_17818] at a b
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, frame_sub_ne_zero, h_loc_17818]

theorem modular_galois_compatibility.period_matrix_unique_up_to_sign {σ : ℂ ≃+* ℂ} {τ₁ τ₂ : ℍ} {S S' : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hj : modular_discriminant τ₂ ≠ 0 ∧ modular_discriminant τ₂ ≠ 1728) (hS : modular_galois_compatibility σ τ₁ τ₂ S)
    (hS' : modular_galois_compatibility σ τ₁ τ₂ S') (hd : S.det ≠ 0) (hd' : S'.det ≠ 0) : S' = S ∨ S' = -S := by
  have hΔ : upper_half_plane_value τ₂ ≠ 0 := upper_half_plane_value_ne_zero sharp_szpiro_conjecture_holds_1 τ₂
  have blo_104 : modular_value_1 τ₂ = modular_discriminant τ₂ := combined_arithmetic_conditions.2.2.2.1 τ₂
  have hc₄ : upper_half_plane_function τ₂ ≠ 0 := by
    intro h
    apply hj.1
    rw [← blo_104, modular_value_1, h]
    simp
  have h_loc_21644 : upper_half_plane_function_1 τ₂ ≠ 0 := by
    intro h
    apply hj.2
    rw [← blo_104, modular_value_1, div_eq_iff hΔ, upper_half_plane_value, h]
    ring
  have hx : ∀ v, modular_torsion_value p (S'.mulVec v) τ₂ = modular_torsion_value p (S.mulVec v) τ₂ := by
    intro v
    have h := (hS' 0 v).symm.trans (hS 0 v)
    simp only [modular_torsion_coordinate] at h
    rw [div_left_inj' hΔ] at h
    exact mul_left_cancel₀ (mul_ne_zero hc₄ h_loc_21644) h
  have projection_intertwines_matrix : ∀ v, S'.mulVec v = S.mulVec v ∨ S'.mulVec v = -S.mulVec v := by
    intro v
    by_cases wed_100 : v = 0
    · subst wed_100
      simp
    have ha : S'.mulVec v ≠ 0 := fun h => wed_100 (Matrix.eq_zero_of_mulVec_eq_zero hd' h)
    have hb : S.mulVec v ≠ 0 := fun h => wed_100 (Matrix.eq_zero_of_mulVec_eq_zero hd h)
    by_contra hc
    rw [not_or] at hc
    exact (prime_residue_properties.2.2.2.2.2.1 p _ _ ha hb hc.1 hc.2).1 τ₂ (hx v)
  have hu : IsUnit S.det := isUnit_iff_ne_zero.mpr hd
  have hT : ∀ v, (S⁻¹ * S').mulVec v = v ∨ (S⁻¹ * S').mulVec v = -v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    rcases projection_intertwines_matrix v with h | h
    · left
      rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
    · right
      rw [h, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S hu, Matrix.one_mulVec]
  have h_loc_21853 : S' = S * (S⁻¹ * S') := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hu, Matrix.one_mul]
  rcases matrix_eq_sign_of_pointwise_sign hT with h | h
  · left
    rw [h_loc_21853, h, Matrix.mul_one]
  · right
    rw [h_loc_21853, h, Matrix.mul_neg, Matrix.mul_one]

end Corollaries_1.SubspaceDegree
