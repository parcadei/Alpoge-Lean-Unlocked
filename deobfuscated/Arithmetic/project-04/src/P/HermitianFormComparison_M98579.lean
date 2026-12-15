import P.CoordinateMatrixTransform_M04318
import P.CoordinateTransformIdentityEqSum_M58051

noncomputable section

open Matrix

namespace w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.DifferentialMatrix

open w_arith.Hyperbolic_1
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.FiniteMatrix_3
open w_arith.Hyperbolic_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.ComplexMatrixMeasure

private theorem exists_linear_map_of_relations {N P R : ℕ} {s : Fin R → Space_1 N} {w : Fin R → Space_1 P}
    (exists_det_difference_representation : ∀ d : Space_1 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0) :
    ∃ G : Space_1 P →ₗ[ℂ] Space_1 N, ∀ d : Space_1 R, G (∑ i, d i • w i) = ∑ i, d i • s i := by
  set W := Fintype.linearCombination ℂ w with hW
  set F := Fintype.linearCombination ℂ s with hF
  have hle : LinearMap.ker W ≤ LinearMap.ker F := fun d hd => by
    simp only [LinearMap.mem_ker, hW, hF, Fintype.linearCombination_apply] at hd ⊢
    exact exists_det_difference_representation d hd
  obtain ⟨G, hG⟩ := LinearMap.exists_extend ((LinearMap.ker W).liftQ F hle ∘ₗ W.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G, fun d => ?_⟩
  have h1 := LinearMap.congr_fun hG ⟨W d, LinearMap.mem_range_self W d⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply] at h1
  simpa only [hW, hF, Fintype.linearCombination_apply] using h1

private theorem hermitian_form_congruence {N P : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (G : Matrix (Fin N) (Fin P) ℂ) (v : Space_1 P) : exists_hermitian_quadratic_potential (Gᴴ * H * G) v = exists_hermitian_quadratic_potential H (G *ᵥ v) := by
  unfold exists_hermitian_quadratic_potential
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

private theorem coordinate_matrix_congruence {N P R : ℕ} (G : Matrix (Fin N) (Fin P) ℂ) (w : Fin R → Space_1 P)
    (h : Matrix (Fin R) (Fin R) ℂ) : G * coordinate_matrix_transform w h * Gᴴ = coordinate_matrix_transform (fun i => G *ᵥ w i) h := by
  unfold coordinate_matrix_transform
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem hermitian_form_comparison {N P R n : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    {h : Matrix (Fin R) (Fin R) ℂ} {u : Space_1 P} {s : Fin R → Space_1 N} {w : Fin R → Space_1 P}
    {c : Fin n → Space_1 R} (hu : exists_bounded_radical_certificate u = 1) (hH : H.IsHermitian) (hh : h.IsHermitian)
    (exists_det_difference_representation : ∀ d : Space_1 R, ∑ i, d i • w i = 0 → ∑ i, d i • s i = 0)
    (hu0 : ∃ d : Space_1 R, ∑ i, d i • w i = u ∧ H *ᵥ ∑ i, d i • s i = 0)
    (hb : ∀ ξ : Space_1 P, ξ ⬝ᵥ u = 0 → exists_bounded_radical_certificate (fun j => ξ ⬝ᵥ ∑ i, c j i • w i) = exists_hermitian_quadratic_potential h fun i => ξ ⬝ᵥ w i) :
    ∑ j, exists_hermitian_quadratic_potential H (∑ i, c j i • s i) = (H * coordinate_matrix_transform s h).trace.re := by
  classical
  obtain ⟨G, hG⟩ := exists_linear_map_of_relations exists_det_difference_representation
  set ConvexEquivariantParametrization := LinearMap.toMatrix' G with h_measurable_43
  have h_loc_10308 : ∀ v, ConvexEquivariantParametrization *ᵥ v = G v := fun v => LinearMap.toMatrix'_mulVec G v
  have h_loc_2234 : ∀ i, ConvexEquivariantParametrization *ᵥ w i = s i := fun i => by
    have := hG (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    rw [h_loc_10308, this]
  obtain ⟨d, hdu, h_le_6266⟩ := hu0
  have h_le_7456 : (ConvexEquivariantParametrizationᴴ * H * ConvexEquivariantParametrization).IsHermitian := isHermitian_conjTranspose_mul_mul ConvexEquivariantParametrization hH
  have h_loc_25121 : (ConvexEquivariantParametrizationᴴ * H * ConvexEquivariantParametrization) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_loc_10308, ← hdu, hG, h_le_6266, Matrix.mulVec_zero]
  have key := hermitian_kernel_criterion hu h_le_7456 h_loc_25121 hh hb
  have hL : ∀ j, exists_hermitian_quadratic_potential (ConvexEquivariantParametrizationᴴ * H * ConvexEquivariantParametrization) (∑ i, c j i • w i) = exists_hermitian_quadratic_potential H (∑ i, c j i • s i) := fun j => by
    rw [hermitian_form_congruence, h_loc_10308, hG]
  simp only [hL] at key
  rw [key, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    coordinate_matrix_congruence]
  simp only [h_loc_2234]

end w_arith.Hyperbolic_1.Log_1.DifferentialIntegration.substitution_of_integral_polynomial_tests.DifferentialMatrix
