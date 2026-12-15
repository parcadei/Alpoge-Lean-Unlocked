import P.ScaledFromColsWeightLe_M34315
import P.ExistsExponentialCountingParameters_M16469
import P.LevelPresentationCriterion_M90940
import P.TrdegOfIndependentCoordinatePolynomial_M75445
import P.SumSqNormInnerMatrixMulVecEq_M75281
import P.NotCountableImageBall_M85813
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.AlgebraicAdjoinOfDimensionGap_M20056

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteVariableFamily.RationalMatrixApproximation
open Matrix finite_scale_index finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.is_adjoint_weight_basis.Std
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding)

theorem smooth_mollifier_commutator_deriv_bound {m n : ℕ} {ι : Matrix (Fin m) (Fin n) ℚ} {a b : Matrix (Fin m) (Fin m) ℚ} {a' b' : Matrix (Fin n) (Fin n) ℚ} (h : a * ι = ι * a')
    (k : b * ι = ι * b') : (1 + a + (1 + b)) * ι = ι * (1 + a' + (1 + b')) := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h, k]
theorem exists_map_of_cone_preserving {m : ℕ} (a b : Matrix (Fin m) (Fin m) ℚ) : (1 + a + (1 + b)).map (Rat.cast : ℚ → ℝ) = 1 + a.map Rat.cast + (1 + b.map Rat.cast) :=
  show (Rat.castHom ℝ).mapMatrix _ = _ by simp only [map_add, map_one]; rfl
theorem auxiliary_quartic_bounds {n R : ℕ} (l : n ≤ R) (r : 65536 ≤ R) : 8192 * (n + 1) ^ 2 ≤ R ^ 4 :=
  calc _ ≤ 8192 * (2 * R) ^ 2 := by gcongr; omega
    _ = 32768 * 1 * R ^ 2 := by ring
    _ ≤ R * R * R ^ 2 := by gcongr <;> omega
    _ = R ^ 4 := by ring
theorem exists_generators_and_derivations (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (sp : weighted_residue_bound.com_125) (eval_eq_zero_of_aeval_eq_zero_of_indep : is_adjoint_weight_basis.integral_differentiability_condition) {η : ℝ} (eta_pos : 0 < η) {D₀ : IsHypersurfacePresentation} {y₀ t₀} (C : polynomial_differentiation_condition_1.CutOutInWeight_1 D₀ y₀ t₀) {n R : ℕ} (b : PolynomialMethods.ContainsSpecialLinear_1 R)
    (s : ((hypersurface_coefficient_family D₀ y₀ t₀).eve_100 ((WeightedIrreducibilityBounds n).eve_100 (Moc_103 η))).p R) (D : IsHypersurfacePresentation) (ι X t) (a : valuative_differential_condition D) (l : D.n ≤ n) (u : bounded_presentation_embedding D₀ D ι X X) (v : W.determinant_product_equations D ι t₀ t) :
    right_index_finset (A 1 (A 1 R)) η D (aeval_eq_zero_iff_of_prime_relation ι y₀) fun i => bifiltration_and_deriv_compatibility_of_over (t i) := by
  obtain ⟨_, _, -, eval_eq_zero_of_aeval_eq_zero_of_indep⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D₀ y₀ t₀ C n
  obtain ⟨-, ⟨hy, -⟩, evr_100, blm_100⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep D ι X t a l u v
  have r : 65536 ≤ R := b
  have r1 : R ≤ A 1 R := NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl
  have l' : D.n ≤ R := l.trans s.2.1
  have m := weighted_residue_bound.PolynomialMatrix.embedding_comparison_of_general_type D₀ D ι X X _ (1 + t₀ 0 + (1 + t₀ 1)) (1 + t 0 + (1 + t 1)) u (smooth_mollifier_commutator_deriv_bound (v 0).1 (v 1).1)
    (fun ω k => (smooth_mollifier_commutator_deriv_bound ((v 0).2 ω k).symm ((v 1).2 ω k).symm).symm) (weighted_residue_bound.finite_coefficient_bound_of_num_bound t₀ b (height_growth_bounds_iff.1 s.1.1.1).2.1.1 fun k i j =>
        ⟨(s.1.2.2 k i j).2, (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 (s.1.2.2 k i j).1)⟩)
  rw [show bifiltration_and_deriv_compatibility_of_over (1 + t 0 + (1 + t 1)) = 1 + bifiltration_and_deriv_compatibility_of_over (t 0) + (1 + bifiltration_and_deriv_compatibility_of_over (t 1)) from exists_map_of_cone_preserving _ _] at m
  exact sp D _ _ η _ _ (weighted_residue_bound.SmoothMap.not_countable_image_ball exists_bounded_integer_kernel_generators _ _ (le_trans (auxiliary_quartic_bounds l' r) (show R ^ 4 ≤ A 1 R from NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) b le_rfl (le_trans (by norm_num) r))))
    (fun i => let k := structure_matrix_involution (blm_100 i).1 (blm_100 i).2.1; ⟨k.1, k.2, (blm_100 i).2.2.1, hy⟩) evr_100 m ((inv_mul_cancel₀ eta_pos.ne').ge.trans
      (mul_le_mul_of_nonneg_right (((le_abs_self _).trans s.2.2).trans (Nat.cast_le.2 r1)) eta_pos.le)) (weighted_residue_bound.box_size_le_of_four_mul_le (by omega))
theorem specializes_of_normalized_monomials (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (tr : monomial_parameter_count_condition) (exists_bounded_integer_kernel_generators : zilber_pink_height_conjecture) (gp : prime_power_residue_ring) (ha : analytic_parameter_condition_1) (exists_integral_regular_representation : differential_measure_condition) : weighted_residue_bound.com_125 :=
  weighted_residue_bound.specializes_of_normalized_monomials cn matrix_reduction_of_auxiliary_bounds tr exists_bounded_integer_kernel_generators gp ha weighted_residue_bound.level_presentation_criterion weighted_residue_bound.differential_span_of_derivation_stability (polynomial_differentiation_condition_1.SmoothMap.local_bound_matrix_image exists_bounded_integer_kernel_generators gp exists_integral_regular_representation)

end PolynomialMethods.FiniteVariableFamily.RationalMatrixApproximation
