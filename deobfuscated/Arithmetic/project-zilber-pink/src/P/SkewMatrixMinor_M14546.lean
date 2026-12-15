import P.MapZetaRatioInvAction_M68061
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M23218
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix SiegelGeometry
open polynomial_differentiation_condition_1 (eval_ratio_field_descent auxiliary_matrix_minor substitution_intermediate_valuation_condition multivariate_polynomial_expansion_condition)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (power_series_order_ideal g) κ R} {S' T' : Matrix κ (power_series_order_ideal g) R} {φ φ' : upper_half_plane_relation g R}
variable (F : OrthogonalTripotentDecomposition Ψ E S S') (F' : OrthogonalTripotentDecomposition Ψ E' T T')
include F
include F'
end
theorem skew_matrix_minor (h : multivariate_polynomial_expansion_condition) (m : ℕ) : PolynomialMethods.FiniteVariableFamily.determinant_product_equations (PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds m) (PolynomialMethods.FiniteVariableFamily.arithmetic_function_family_of_intertwining 9) PolynomialMethods.FiniteVariableFamily.WeightedIrreducibilityBounds fun (c : ℕ) => ∀ (ψ e : transform_compatible m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → auxiliary_matrix_minor B ψ → auxiliary_matrix_minor B ψ⁻¹ → auxiliary_matrix_minor B e → e * e = e →
    matrix_pair_compatibility_1 ψ e e → e.rank = 2 * g → ∃ S S', OrthogonalTripotentDecomposition (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      auxiliary_matrix_minor ((B + 2) ^ c) S ∧ auxiliary_matrix_minor ((B + 2) ^ c) S' := (h m).projective_point_condition_mono fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have shifted_commutator_sandwich_eq_zero : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have mul_106 : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose shifted_commutator_sandwich_eq_zero).symm
  let P : power_series_order_ideal (g + g') ≃ power_series_order_ideal g ⊕ power_series_order_ideal g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_loc_4494 : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : upper_half_plane_relation g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : upper_half_plane_relation g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, shifted_commutator_sandwich_eq_zero]
  have exists_square_decomposition_of_quartic : (fromBlocks σ 0 0 (1 : upper_half_plane_relation g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : upper_half_plane_relation g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, mul_106]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (auxiliary_minor_from_blocks le_one_sub_inv_mul map_zeta_ratio_inv_action).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (auxiliary_minor_from_blocks iterate_two_pow_le_ack map_zeta_ratio_inv_action).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_loc_4494, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_loc_4494, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) exists_square_decomposition_of_quartic
end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
