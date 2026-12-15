module
public import P.RowExponent_M23174
public import P.AevalHomogeneousScale_M10065

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition

open MvPolynomial Matrix

theorem sum_coeff_update_row_det {g : ℕ} {ε : Type} (h : ε → Fin g → ℂ) (Λ : Matrix (Fin g) (Fin g) ℂ)
    (E : Fin g → ε) (hΛ : IsUnit Λ.det) (j : Fin g) :
    ∑ j', C (h (E j') j) * (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j' X).det =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l j) * (X l : MvPolynomial (Fin g) ℂ) := by
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i => h (E i) ᵥ* Λ with h_arg_14139
  set MultiplicativeBifiltration : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := A.map C with h_loc_13737
  set h_loc_12227 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ.map C with h_cont_85
  set h_loc_10406 : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Λ⁻¹.map C with h_arg_316
  set Hc : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) ℂ) := Matrix.of fun i l => C (h (E i) l) with h_loc_1738
  have hA : MultiplicativeBifiltration = Hc * h_loc_12227 := by
    ext a l
    simp [h_loc_13737, h_arg_14139, h_loc_1738, h_cont_85, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  set cof : Fin g → MvPolynomial (Fin g) ℂ := fun j' => (MultiplicativeBifiltration.updateRow j' X).det with h_loc_11972
  have h_loc_16502 : cramer MultiplicativeBifiltrationᵀ X = cof := by
    funext j'
    rw [cramer_apply, updateCol_transpose, det_transpose]
  have key := mulVec_cramer MultiplicativeBifiltrationᵀ X
  rw [h_loc_16502, det_transpose] at key
  have hinv : h_loc_10406ᵀ * h_loc_12227ᵀ = 1 := by
    rw [← transpose_mul, h_arg_316, h_cont_85, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hΛ,
      Matrix.map_one _ (map_zero C) (map_one C), transpose_one]
  have h1 : Hcᵀ *ᵥ cof = MultiplicativeBifiltration.det • (h_loc_10406ᵀ *ᵥ X) := by
    have h2 := congrArg (fun v => h_loc_10406ᵀ *ᵥ v) key
    simp only [hA, transpose_mul, mulVec_mulVec, ← Matrix.mul_assoc, hinv, Matrix.one_mul, mulVec_smul] at h2
    rw [hA]
    exact h2
  have h3 := congrFun h1 j
  simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul, h_loc_1738, h_arg_316, Matrix.of_apply,
    Matrix.map_apply] at h3
  rw [RingHom.map_det]
  exact h3

theorem polynomial_determinant_identity : determinant_twisted_substitution_identity := by
  intro g s D ε _ _ h Λ E Ψ hΛ hΨ
  rw [← AlgHom.comp_apply, comp_aeval]
  have h_loc_8305 : ∀ q : Fin s × Fin g, aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
        (∑ e, C (h e q.2) * X (q.1, e)) =
      C (Matrix.of fun i => h (E i) ᵥ* Λ).det * ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l) := by
    intro q
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h1 := congrArg (rename fun l => (q.1, l)) (sum_coeff_update_row_det h Λ E hΛ q.2)
    simp only [map_sum, map_mul, rename_C, rename_X, Finset.mul_sum] at h1
    exact h1
  simp_rw [h_loc_8305]
  rw [w_arith.AnalyticHypotheses.aeval_homogeneous_scale hΨ, ← map_pow]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.skolem_bound_condition
