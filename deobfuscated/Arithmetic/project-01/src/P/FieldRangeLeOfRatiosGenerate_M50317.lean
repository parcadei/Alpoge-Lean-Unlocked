import P.AffineRelationSystem_M41489
import P.HeightRatioLe_M35066
import P.MatrixSubmoduleBoundCombined_M40629
set_option autoImplicit false

attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images

namespace ValuedPolynomialAlgebra.PolynomialCoordinates_7
end ValuedPolynomialAlgebra.PolynomialCoordinates_7
namespace AlgebraicCoordinates.PolynomialCoordinates_7
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.PolynomialCoordinates_7
variable [lie_coordinate_transform]
open MvPolynomial Height Matrix
open E291425 (base_field)
noncomputable section

theorem homogeneous_ideal_vanishes_smul {M : ℕ} (I : Ideal (MvPolynomial (Fin (M + 1)) base_field)) (hI : ValuedFieldExtensions_6.Hom I)
    (x : Fin (M + 1) → base_field) (t : base_field) (h : I ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing base_field x) : I ≤ ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing base_field (t • x) := by
  intro P hP
  have key : ∀ m, aeval (t • x) (homogeneousComponent m P) = 0 := fun m => by
    rw [E291425.aeval_smul_of_homogeneous_3 (homogeneousComponent_isHomogeneous m P)]
    have := h (hI P hP m)
    simp only [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker] at this
    rw [this, mul_zero]
  simp only [ValuedFieldExtensions_6.eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker]
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun m _ => key m

theorem local_bounds_normalized_coordinates {M : ℕ} (r : Fin (M + 1) → matrix_index_space) (j : Fin (M + 1)) :
    AlgebraicCoordinates.M.Moc_103 (AlgebraicCoordinates_1.lie_hom_of_commutator r) (fun i => r i / r j) := fun i => height_ratio_le r i j

theorem le_mul_of_difference_bound {ι : Type} {U V : ℝ} {q : ι → matrix_index_space} (h : AlgebraicCoordinates.M.Moc_103 U q) (hUV : U ≤ V) : AlgebraicCoordinates.M.Moc_103 V q := by
  intro i
  exact (h i).trans hUV

theorem field_range_le_of_ratios_generate : AlgebraicCoordinates.M.ThetaDivisionTower := by
  intro M κ δ D k G h_loc_2816 h_loc_3277 U hei_109 H hH
  have := h_loc_2816.le
  have := D.two
  obtain ⟨x, hxP, hxH⟩ := h_loc_2816.dense H hH
  obtain ⟨-, e, -, he⟩ := hH
  obtain ⟨c, h_loc_21733⟩ := h_loc_2816.next (l := 1) (D.dist_le_of_approximates_linear (by omega) hxP)
  have hxU := hei_109 x (D.dist_le_of_approximates_linear (by omega) hxP)
  have hyU := hei_109 _ h_loc_21733
  rw [Matrix.one_mulVec] at hxU hyU
  obtain ⟨hx0, hxI, hxq, -⟩ := hxP
  obtain ⟨hy0, -, polynomial_descent_of_dehomogenization, -⟩ := h_loc_21733
  choose q hq using hxq
  choose q' hq' using polynomial_descent_of_dehomogenization
  have ex : x = algebraMap matrix_index_space base_field ∘ q := funext hq
  have specialize_coefficients : c • ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F x = algebraMap matrix_index_space base_field ∘ q' := funext hq'
  rw [ex, ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1] at hxU
  rw [specialize_coefficients, ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1] at hyU
  obtain ⟨m, hm⟩ : ∃ m, q m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext fun i => (hq i).trans (by simp [h i]))
  obtain ⟨m', hm'⟩ : ∃ m, q' m ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext fun i => (hq' i).trans (by simp [h i]))
  have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
  have hm0 : ((q m : matrix_index_space) : base_field) ≠ 0 := valuation_bound_of_finset_bound hm
  have h_loc_24250 : ((q' m' : matrix_index_space) : base_field) ≠ 0 := valuation_bound_of_finset_bound hm'
  have exc_101 : ((q m : matrix_index_space) : base_field)⁻¹ ≠ 0 := inv_ne_zero hm0
  have specialize_integer_variables : (fun i => ((q i / q m : matrix_index_space) : base_field)) = ((q m : matrix_index_space) : base_field)⁻¹ • x := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hq i, coe_div_1, div_eq_inv_mul]
  refine ⟨fun i => ((q i / q m : matrix_index_space) : base_field), ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    refine ⟨by rw [specialize_integer_variables]; exact homogeneous_ideal_vanishes_smul D.I D.hom x _ hxI, fun i => q i / q m, fun i => q' i / q' m',
      c * (((q m : matrix_index_space) : base_field)⁻¹ ^ δ)⁻¹ * ((q' m' : matrix_index_space) : base_field)⁻¹,
      le_mul_of_difference_bound (local_bounds_normalized_coordinates q m) hxU, le_mul_of_difference_bound (local_bounds_normalized_coordinates q' m') hyU,
      mul_ne_zero (mul_ne_zero hc0 (inv_ne_zero (pow_ne_zero _ exc_101))) (inv_ne_zero h_loc_24250), rfl, ?_⟩
    funext j
    dsimp only
    have happ : ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F (((q m : matrix_index_space) : base_field)⁻¹ • x) j =
        ((q m : matrix_index_space) : base_field)⁻¹ ^ δ * ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F x j := E291425.aeval_smul_of_homogeneous_3 (D.induced_element_map j) _ x
    have h_loc_23498 : c * ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F x j = ((q' j : matrix_index_space) : base_field) := hq' j
    have htd : ((q m : matrix_index_space) : base_field)⁻¹ ^ δ ≠ 0 := pow_ne_zero _ exc_101
    rw [specialize_integer_variables, Pi.smul_apply, smul_eq_mul, happ, coe_div_1, div_eq_mul_inv, ← h_loc_23498]
    rw [show c * (((q m : matrix_index_space) : base_field)⁻¹ ^ δ)⁻¹ * ((q' m' : matrix_index_space) : base_field)⁻¹ *
        (((q m : matrix_index_space) : base_field)⁻¹ ^ δ * ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F x j) = c * ValuedFieldExtensions_3.cont_diff_at_complex_linear_apply D.F x j * ((q' m' : matrix_index_space) : base_field)⁻¹ *
        ((((q m : matrix_index_space) : base_field)⁻¹ ^ δ) * (((q m : matrix_index_space) : base_field)⁻¹ ^ δ)⁻¹) by ring,
      mul_inv_cancel₀ htd, mul_one]
  · rw [specialize_integer_variables, AlgebraicCoordinates_1.eval_smul_of_homogeneous he]
    exact mul_ne_zero (pow_ne_zero _ exc_101) hxH

end
end AlgebraicCoordinates.PolynomialCoordinates_7

