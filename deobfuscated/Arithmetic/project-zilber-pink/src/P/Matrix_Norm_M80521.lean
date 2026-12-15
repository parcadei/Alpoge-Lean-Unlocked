import P.PermutedCoordinateValuationGap_M68241
import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix finite_scale_index.L finite_scale_index.fib_100.MatrixNorm_1
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)
open NormedSpace (exp)

theorem mid : exists_locus_preserving_involution := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := exists_adjoint_exponential h.1 (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2) hy.1 hy.2
  have h1 := mem_homogeneous_system_1 h.1
  have s2 := intertwiner_mul_self h1.1
  have ope_100 : ∀ Z, subset_polynomial D.L y₁ Z → affine_map_intertwines D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * affine_map_intertwines D.L y₁ := fun Z q =>
    calc _ = affine_map_intertwines D.L y₁ * (exp (ad D.L ℝ Z) * affine_map_intertwines D.L y₁) * affine_map_intertwines D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D (affine_map_intertwines D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, parabolic_lie_automorphism_affine h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := exists_adjoint_exponential (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, ope_100 Z q, ← mulVec_mulVec, affine_matrix_mul_vec_self, ← ad_neg_2]
    exact exp_ad_mem _ h.1⟩
  have definable_coordinate_bounds := finite_family_condition_mul (exp_ad_preserves_locus D Y) bounded_relation_complexity_of_section_coordinate
  refine ⟨_, definable_coordinate_bounds, ?_, by rw [← mulVec_mulVec, affine_matrix_mul_vec_self], fun x hx => ⟨definable_coordinate_bounds.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (affine_map_intertwines D.L y₁), ope_100 Y p, mul_assoc, s2, mul_one, exp_mul_exp_neg]
  have a : affine_map_intertwines D.L y₁ *ᵥ x - y₁ ∈ derivation_residue_set U := by
    have e : affine_map_intertwines D.L y₁ *ᵥ x - y₁ = affine_map_intertwines D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, affine_matrix_mul_vec_self]
    rw [e, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ affine_map_intertwines D.L y₁ *ᵥ x ∈ derivation_residue_set U := by
    rw [← sub_add_cancel (affine_map_intertwines D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (lie_sub_of_sub h.2.1 Y m _ a) (ad_mem_residue_set h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (affine_map_intertwines D.L y₁ *ᵥ x)]
  exact add_mem (exp_div_mem_ball (lie_sub_of_sub h.2.1 Y m) b) a

end finite_scale_index.Z.PolynomialDifferentials_2
