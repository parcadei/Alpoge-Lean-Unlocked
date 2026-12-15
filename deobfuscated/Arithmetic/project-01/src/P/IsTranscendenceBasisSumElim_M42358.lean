import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section

namespace TorsionPoints_1.P.GaloisRigidEquations
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma local_parameter_mul {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : local_parameter R (a * b) = local_parameter R a * local_parameter R b := by
  ext i k; simp [local_parameter, mul_apply]

lemma local_parameter_one_1 {R : Type} [Ring R] : local_parameter R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [local_parameter, one_apply, h]

lemma cast_mul_vec_div_1 (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (local_parameter ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((local_parameter ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, local_parameter]

lemma cast_matrix_mul_vec_1 (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (local_parameter ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, local_parameter]

lemma rat_cast_matrix_mul (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (local_parameter ℝ a * b).map Complex.ofReal = local_parameter ℂ a * b.map Complex.ofReal := by
  ext i k; simp [local_parameter, mul_apply]

lemma of_real_mul_local_parameter (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * local_parameter ℝ a).map Complex.ofReal = b.map Complex.ofReal * local_parameter ℂ a := by
  ext i k; simp [local_parameter, mul_apply]

lemma bijective_smul_differential_pow (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => local_parameter ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => local_parameter ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← local_parameter_mul, Units.inv_mul, local_parameter_one_1, one_mulVec]
  · simp only [mulVec_mulVec, ← local_parameter_mul, Units.mul_inv, local_parameter_one_1, one_mulVec]

end TorsionPoints_1.P.GaloisRigidEquations

open TorsionPoints_1.P.GaloisRigidEquations Matrix in
theorem TorsionPoints_1.P.is_transcendence_basis_sum_elim : TorsionPoints_1.field_valuation_condition_2 := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold TorsionPoints_1.Dua_100 at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * TorsionPoints_1.local_parameter ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => TorsionPoints_1.local_parameter ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, cast_mul_vec_div_1]
    rw [e]; exact hb.comp (bijective_smul_differential_pow γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, cast_matrix_mul_vec_1, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, cast_matrix_mul_vec_1]⟩
  · rw [Matrix.mul_assoc, ← rat_cast_matrix_mul, hc, of_real_mul_local_parameter, ← Matrix.mul_assoc, hj, Matrix.smul_mul]
