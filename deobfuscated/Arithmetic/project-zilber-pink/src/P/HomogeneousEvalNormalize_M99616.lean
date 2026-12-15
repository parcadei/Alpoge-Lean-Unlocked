import P.ExistsBoundedAnnihilatorOfAeval_M79234

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.L finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem homogeneous_eval_normalize (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : complex_coordinate_condition H.n ℝ) : ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x) * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * ad H.L ℝ x := by
  induction (mem_derivation_residue_set_top : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [lifted_matrix_mul_vec, ad_rat_cast_2, ad_rat_cast_2, ← matrix_transform_mul_1, ← a, matrix_transform_mul_1]
  | zero => simp [ad_zero_2]
  | add x z _ _ a b => rw [mulVec_add, ad_add_3, ad_add_3, intertwines_add a b]
  | smul c x _ a => rw [mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, intertwine_smul c a]
end PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
