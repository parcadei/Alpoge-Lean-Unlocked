import P.ExistsUniformAdjointResidualBound_M47487

set_option autoImplicit false
noncomputable section
open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace period_function_space
variable {n : ℕ}

theorem ana_103 (X : E n →L[ℝ] E n) (w : E n) : dist_le_of_approximates_linear X w = (1 / 2 : ℝ) • (X w + I • X (I • w)) := rfl

theorem cont_diff_at_smul_fderiv_apply {A : E n →L[ℝ] E n} (h : is_admissible_operator A) (c : ℂ) (w : E n) : A (c • w) = c • A w := by
  have e : ∀ y : E n, c • y = c.re • y + c.im • I • y := fun y => by
    conv_lhs => rw [← re_add_im c, add_smul, mul_smul]
    rfl
  rw [e, map_add, map_smul, map_smul, h, ← e]

theorem aeval_preserves_congruence {A : E n →L[ℝ] E n} (h : is_admissible_operator A) (w : E n) : A w = exists_section_derivative_matrix A *ᵥ w := by
  have e : w = ∑ j, w j • (Pi.single j 1 : E n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  conv_lhs => rw [e, map_sum]
  simp [cont_diff_at_smul_fderiv_apply h, exists_section_derivative_matrix, mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem det_eq_vandermonde_sum {A : E n →L[ℝ] E n} (h : is_admissible_operator A) : A.det = ‖(exists_section_derivative_matrix A).det‖ ^ 2 := by
  have e : (A : E n →ₗ[ℝ] E n) = (toLin' (exists_section_derivative_matrix A)).restrictScalars ℝ := LinearMap.ext fun w => aeval_preserves_congruence h w
  rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, normSq_eq_norm_sq]

theorem wei_130 {A : E n →L[ℝ] E n} (h : is_admissible_operator A) (B : E n →L[ℝ] E n) : exists_section_derivative_matrix (A ∘L B) = exists_section_derivative_matrix A * exists_section_derivative_matrix B :=
  Matrix.ext fun i j => congrFun (aeval_preserves_congruence h (B (Pi.single j 1))) i

theorem bounded_polynomial_projection (J : transform_compatible n) : (J.map (starRingEnd ℂ)).det = starRingEnd ℂ J.det := ((starRingEnd ℂ).map_det J).symm

theorem matrix_reduction_of_auxiliary_bounds (J : transform_compatible n) : (J.map (starRingEnd ℂ))ᴴ = Jᵀ := by
  ext i j
  simp

def exists_map_of_cone_preserving (J : transform_compatible n) : E n →L[ℝ] E n := (LinearMap.toContinuousLinearMap (toLin' J)).restrictScalars ℝ
theorem cone_map_eq_mul_vec (J : transform_compatible n) (w : E n) : exists_map_of_cone_preserving J w = J *ᵥ w := rfl
theorem cone_map_admissible (J : transform_compatible n) : is_admissible_operator (exists_map_of_cone_preserving J) := fun y => mulVec_smul J I y
theorem section_matrix_reconstruction (J : transform_compatible n) : exists_section_derivative_matrix (exists_map_of_cone_preserving J) = J := by
  ext i j
  simp [exists_section_derivative_matrix, cone_map_eq_mul_vec]
theorem comp_eq_id_of_mul_eq_one {J K : transform_compatible n} (h : J * K = 1) : exists_map_of_cone_preserving J ∘L exists_map_of_cone_preserving K = .id ℝ _ := ContinuousLinearMap.ext fun w => by
  show J *ᵥ K *ᵥ w = w
  rw [mulVec_mulVec, h, one_mulVec]

open scoped MatrixOrder in
theorem definable_coordinate_bounds {g : transform_compatible n} (h : g.PosDef) : ∃ B : transform_compatible n, g = Bᴴ * B := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.posSemidef.nonneg

end period_function_space
open period_function_space

theorem continuous_differential : smooth_map_condition := by
  intro n
  refine ⟨fun A h => ⟨det_eq_vandermonde_sum h, aeval_preserves_congruence h, wei_130 h, fun X => ⟨?_, ?_⟩, ?_, fun g => ⟨fun B => ?_, fun w => ?_, ?_, fun p d => ?_⟩⟩,
    fun g p => ?_, fun a X Y => ⟨?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun w => ?_
    show dist_le_of_approximates_linear _ w = A (dist_le_of_approximates_linear X w)
    rw [ana_103, ana_103, A.map_smul, A.map_add, h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    show dist_le_of_approximates_linear _ w = dist_le_of_approximates_linear X (A w)
    rw [ana_103, ana_103, ← h]
    rfl
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [ana_103, h, smul_smul, I_mul_I]
    simp
  · simp only [pull, wei_130 h, transpose_mul, Matrix.map_mul, Matrix.mul_assoc]
  · have e : star (exists_section_derivative_matrix A *ᵥ w) = (exists_section_derivative_matrix A).map (starRingEnd ℂ) *ᵥ star w := by
      ext i
      simp [mulVec, dotProduct]
    rw [transformation_factor, transformation_factor, pull, aeval_preserves_congruence h, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  · rw [pull, det_mul, det_mul, det_transpose, bounded_polynomial_projection, det_eq_vandermonde_sum h, ← normSq_eq_norm_sq, ← mul_conj]
    ring
  · rw [pull, ← matrix_reduction_of_auxiliary_bounds]
    refine p.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun e => d ?_)))
    rw [bounded_polynomial_projection, map_eq_zero] at e
    rw [det_eq_vandermonde_sum h, e, norm_zero, zero_pow two_ne_zero]
  · have d := p.det_pos
    obtain ⟨B, rfl⟩ := definable_coordinate_bounds p
    have d0 : (B.map (starRingEnd ℂ)).det ≠ 0 := fun e => by
      rw [bounded_polynomial_projection, map_eq_zero] at e
      rw [det_mul, e, mul_zero] at d
      exact d.ne rfl
    have u := isUnit_iff_ne_zero.2 d0
    refine ⟨(Complex.pos_iff.1 d).1, Complex.ext rfl (Complex.pos_iff.1 d).2.symm, exists_map_of_cone_preserving (B.map (starRingEnd ℂ)), exists_map_of_cone_preserving (B.map (starRingEnd ℂ))⁻¹,
      cone_map_admissible _, cone_map_admissible _, comp_eq_id_of_mul_eq_one (mul_nonsing_inv _ u), comp_eq_id_of_mul_eq_one (nonsing_inv_mul _ u), ?_, ?_⟩
    · rw [det_eq_vandermonde_sum (cone_map_admissible _), section_matrix_reconstruction]
      exact pow_pos (norm_pos_iff.2 d0) 2
    · rw [pull, section_matrix_reconstruction, Matrix.mul_one]
      congr 1
      ext i j
      simp
  · refine ContinuousLinearMap.ext fun w => ?_
    show dist_le_of_approximates_linear _ w = a • dist_le_of_approximates_linear X w + dist_le_of_approximates_linear Y w
    rw [ana_103, ana_103, ana_103]
    ext i
    simp only [_root_.add_apply, _root_.smul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, real_smul]
    ring
  · refine ContinuousLinearMap.ext fun w => ?_
    rw [ana_103, ana_103, ana_103, smul_smul I I w, I_mul_I, neg_one_smul, map_neg]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, real_smul]
    push_cast
    linear_combination (-4⁻¹ * X w i) * I_mul_I

end ProjectiveVarieties_1.centralizes_rational_vector
