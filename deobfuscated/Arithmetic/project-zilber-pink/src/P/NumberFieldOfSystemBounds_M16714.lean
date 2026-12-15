import P.WeightEqOfDiagonalNeZero_M54152
import P.NaturalSubmoduleCondition_M06189
import P.ExistsCompatibleCongruentFamily_M56635
import P.TorusLieLiftExpressionBound_M54977
import P.NormKroneckerEqMul_M18682
import P.PointedSubmoduleFiniteness_M89640
import P.ModuleConditionOfExtension_M84024
import P.MatrixFinitenessBound_M76973
import P.EvalDetMulDet_M44228
import P.FiniteSystemHypotheses_M32525
set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.L
open SiegelGeometry is_admissible_matrix is_admissible_matrix.complex_span_of_rational_vectors
theorem correspondence_submodule_bound (h : FiniteSystemHypotheses) : galois_equivariant_correspondence_growth.lifted_coordinate_height_difference_bound := I.matrix_submodule_of_orbit_bounds h.h0 h.h1 ArithmeticMatrixTheory.correspondence_group_condition I.auxiliary_polynomial_substitution_1 h.nz
theorem field_bound_of_finite_system (x : Ext) (h : FiniteSystemHypotheses) : number_field_matrix_comparison_1 :=
  have prepend_two_weights := MatrixSubmodule_3.complex_span_matrix_criterion period_coordinate_list.pointed_submodule_finiteness
  number_field_of_matrix_bounds x h.h0 h.h1 (ArithmeticMatrixTheory.module_condition_of_extension x h.h0 h.h1 h.eventually_residue_span_bound) (arithmetic_lie_lift_expression_bound.field_bound_of_tensor_lattice h.h0) (ArithmeticMatrixTheory.integral_module_of_pointed_algebra h.nz x h.h0 h.h1 h.eventually_residue_span_bound (PointedDifferentialAlgebra.submodule_bound_of_coefficient_norm x.fr.coefficient_norm_4))
    (MatrixSubmodule_2.integer_submodule_condition prepend_two_weights) (exists_residue_relation_for_swap_matrix x) (extension_submodule_condition x) (submodule_bound_of_analytic_map period_coordinate_list.pointed_submodule_finiteness x.scaled_det_eq_of_mem_span.1 x.scaled_det_eq_of_mem_span.2.1) (matrix_bound_of_prime_subgroup x h.h0 h.h1 (correspondence_submodule_bound h) h.eventually_residue_span_bound matrix_submodule_estimate h.pt
      (weight_eq_of_diagonal_ne_zero (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span)) (arithmetic_matrix_of_galois_extension h.h0 h.h1 (correspondence_submodule_bound h) h.power_growth_estimate_of_le_pow h.nz h.transpose_mul_form_eq_form_mul (matrix_bound_of_galois_displacement h.h1 h.p1 h.bracket_quadratic_form_le) h.eva_104)
      (module_bound_of_polynomial_matrix x.fr PolynomialMatrix_4.matrix_finiteness_bound) (prime_subgroup_of_extension x) (ColumnSpace.natural_submodule_condition x.fr.exponential_coordinates prepend_two_weights))
theorem arithmetic_matrix_estimate_1 (go : square_corner_number_field_polynomial_condition) {g M : ℕ} (l : Ari_100 6 g M) : matrix_height_and_paired_bounds g M (PolynomialMatrix_4.E 95 M) :=
  ⟨(go g M l).pure.1.1, (go g M l).low, ⟨_, _, (go g M l).good⟩,
    _, _, (go g _ (l.galois_prime_set_estimate (pow_pos l.1 2) (dvd_pow_self M two_ne_zero))).good⟩
theorem number_field_of_system_bounds (x : Ext) (h : FiniteSystemHypotheses) (go : square_corner_number_field_polynomial_condition) : torus_lie_lift_expression_bound := by
  intro g M l r R exists_common_period_mod_ideal T k _ y hy
  obtain ⟨c, b, lc⟩ := field_bound_of_finite_system x h g M _ (arithmetic_matrix_estimate_1 go (l.mono (by norm_num) le_rfl)) r R exists_common_period_mod_ideal.1 ((Nat.le_add_left r g).trans exists_common_period_mod_ideal.2)
  refine (lc T k y hy).imp fun N a => ⟨a.1, a.2.trans (pow_le_pow_right₀ ?_ (PolynomialMatrix_4.up b))⟩
  have : 0 ≤ galois_equivariant_correspondence_growth.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
theorem correspondence_field_bound (x : Ext) (h : FiniteSystemHypotheses) (go : square_corner_number_field_polynomial_condition) {g M : ℕ} (l : Ari_100 6 g M) : galois_equivariant_correspondence_growth.level_condition_1 g M := fun r =>
  (field_bound_of_finite_system x h g M _ (arithmetic_matrix_estimate_1 go l) r _ (Nat.le_add_right _ r) (Nat.le_add_left r _)).imp fun _ a => a.2
end differentiable_function_integral_estimate.L
