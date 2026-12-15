import P.PolynomialMatrixCriterion_M49751
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ExistsPositiveTraceRatio_M89270
import P.ReducedGramCoordinateBound_M19083

set_option autoImplicit false
namespace PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_4
theorem matrix_bound_le_polynomial_bound (k R : ℕ) : PolynomialMatrix_4.E k R ≤ PolynomialMethods.A k R := by
  have t : ∀ x j, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [PolynomialMatrix_4.refinement_succ_eq_mul, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [PolynomialMatrix_4.growth_succ_1, PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_succ]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (PolynomialMatrix_4.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ PolynomialMatrix_4.E k R) : (Moc_103 x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (matrix_bound_le_polynomial_bound k R)))
theorem determinant_product_equations_of_pos (o : SiegelGeometry.binary_relation_polynomials) (g : ℕ) (h : 0 < c) : determinant_product_equations ((WeightedIrreducibilityBounds g).eve_100 (Moc_103 c)) 4 Moc_103 (norm_sq_mul_pow_le_sum_of_squares fun _ : True => o g c h) :=
  .to_lang_silverman_variety (j := 2) (o g c h) fun R b s => (SiegelGeometry.polynomial_matrix_criterion_2 g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem exists_bounded_homogeneous_matrix (o : SiegelGeometry.coordinate_degree_condition) (g : ℕ) (h : 0 < c) : determinant_product_equations ((WeightedIrreducibilityBounds (g + g)).eve_100 (Moc_103 c)) 3 Moc_103 (norm_sq_mul_pow_le_sum_of_squares fun _ : True => o (SiegelGeometry.power_series_order_ideal g) c h) :=
  .to_lang_silverman_variety (j := 1) (o _ c h) fun R b s => (SiegelGeometry.matrix_finiteness_holds (SiegelGeometry.power_series_order_ideal g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end PolynomialMethods.FiniteVariableFamily.PolynomialDifferentiation_4
