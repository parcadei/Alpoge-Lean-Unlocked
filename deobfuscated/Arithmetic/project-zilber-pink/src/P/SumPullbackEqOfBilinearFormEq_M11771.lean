import P.ExistsIntegralCommutatorExpansion_M92669

set_option autoImplicit false
noncomputable section
namespace Sym_100.MatrixDifferential
open Matrix Complex differential_continuity_condition differential_continuity_condition.OrthogonalCoordinateConditions Sym_100.B
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal arithmeticAction_1 den is_compatible_complex_structure_1 exists_uniform_specialization_bounds exi_130 complex_of_rooted_direction_system toR exists_derivation_over_algebraic_extension SmallRangeSequence dyadic_quadratic_valuation_bound derivation_residue_set dist_le_of_approximates_linear PlaceSpecialization coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list finite_type_of_open_fiber_point lie_subspace_compatible analytic_sequence_of_auxiliary_hypotheses)
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration homogeneous_system_of_integral_extension prime_quotient_substitution_relations mollify_support_and_fderiv DifferentialGeneratingSystem IntegralDifferentialBasis real_matrix_condition is_arithmetic_subgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : IntegralLieBracket n} {J₀ : Fin n → ℝ}

theorem intertwine_transformed_weight (x : Fin n → ℝ) : (ad L ℝ x).map ofReal = ad L ℂ fun i => x i := by
  ext p q; simp [ad, Matrix.sum_apply]

theorem exists_transformed_coordinate_family {γ : GL (Fin n) ℤ} (h : real_matrix_condition L J₀ γ) {x : Fin n → ℝ} {F : DifferentialGeneratingSystem L J₀} (f : IntegralDifferentialBasis L J₀ x F) :
    IntegralDifferentialBasis L J₀ (finite_scale_index.arithmeticAction_1 γ x) (exists_congruent_lift_of_small_coordinates ℂ γ * of F :) := by
  refine ⟨h.2.subset ⟨x, f.1, rfl⟩, ?_, (rank_mul_eq_right_of_isUnit_det (exists_congruent_lift_of_small_coordinates ℂ γ) (of F)
    (isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul γ).1)).trans f.2.2⟩
  show (ad L ℝ (finite_scale_index.arithmeticAction_1 γ x)).map ofReal * (exists_congruent_lift_of_small_coordinates ℂ γ * of F) = I • (exists_congruent_lift_of_small_coordinates ℂ γ * of F)
  rw [intertwine_transformed_weight, show (fun i => ((finite_scale_index.arithmeticAction_1 γ x i : ℝ) : ℂ)) = exists_congruent_lift_of_small_coordinates ℂ γ *ᵥ fun i => (x i : ℂ) from
    funext fun i => by simp [finite_scale_index.arithmeticAction_1, mulVec, dotProduct], ← Matrix.mul_assoc, ← mul_ad_eq_ad_mul h, Matrix.mul_assoc, ← intertwine_transformed_weight, f.2.1,
    Matrix.mul_smul]

theorem lifted_basis_of_det_ne_zero {x : Fin n → ℝ} {F : DifferentialGeneratingSystem L J₀} (f : IntegralDifferentialBasis L J₀ x F) {u : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ}
    (h : u.det ≠ 0) : IntegralDifferentialBasis L J₀ x (of F * u :) := by
  refine ⟨f.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) h.isUnit).trans f.2.2⟩
  show (ad L ℝ x).map ofReal * (of F * u) = I • (of F * u)
  rw [← Matrix.mul_assoc, f.2.1, Matrix.smul_mul]

theorem presentation_support_restriction {k : ℕ} {F : Matrix (Fin n) (Fin k) ℂ} (h : F.rank = k) {u v : Matrix (Fin k) (Fin k) ℂ}
    (e : F * u = F * v) : u = v := by
  have a := F.mulVecLin.finrank_range_add_finrank_ker
  rw [show Module.finrank ℂ F.mulVecLin.range = k from h, Module.finrank_fin_fun] at a
  have b := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (show Module.finrank ℂ F.mulVecLin.ker = 0 by omega))
  exact exists_endomorphism_of_transcendence_basis fun x y => congrArg _ (b (show F *ᵥ u *ᵥ y = F *ᵥ v *ᵥ y by rw [mulVec_mulVec, mulVec_mulVec, e]))

theorem sum_100 {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) (u : Matrix (Fin k) (Fin k) ℂ) :
    ‖((F * u)ᴴ * scaled_mul_mem_filtration L ℂ * (F * u)).det‖ = ‖u.det‖ ^ 2 * ‖(Fᴴ * scaled_mul_mem_filtration L ℂ * F).det‖ := by
  rw [show (F * u)ᴴ * scaled_mul_mem_filtration L ℂ * (F * u) = uᴴ * (Fᴴ * scaled_mul_mem_filtration L ℂ * F) * u by
    simp only [conjTranspose_mul, Matrix.mul_assoc], det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
  ring

theorem preserves_hermitian_gram {γ : GL (Fin n) ℤ} (h : real_matrix_condition L J₀ γ) {k : ℕ} (F : Matrix (Fin n) (Fin k) ℂ) :
    (exists_congruent_lift_of_small_coordinates ℂ γ * F)ᴴ * scaled_mul_mem_filtration L ℂ * (exists_congruent_lift_of_small_coordinates ℂ γ * F) = Fᴴ * scaled_mul_mem_filtration L ℂ * F := by
  conv_rhs => rw [← transpose_mul_form_mul_eq_1 h]
  rw [conjTranspose_mul, show (exists_congruent_lift_of_small_coordinates ℂ γ)ᴴ = (exists_congruent_lift_of_small_coordinates ℂ γ)ᵀ from Matrix.ext fun i j => by simp]
  simp only [Matrix.mul_assoc]

end Sym_100.MatrixDifferential
