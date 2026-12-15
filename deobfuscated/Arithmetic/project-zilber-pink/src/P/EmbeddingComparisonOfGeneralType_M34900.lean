import P.IntermediateFieldSpecializationPrincip_M36625
import P.SiegelRepresentationCondition_M26487
import P.MatrixRelationCombine_M33562
import P.CompatibleSubspaceEstimate_M73512
import P.ExistsUniformIntegralSpanBound_M83926

set_option autoImplicit false
namespace ArithmeticAlgebra.IntegerMatrix
open finite_scale_index PolynomialMethods PolynomialMethods.K
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include g
theorem finite_bound_of_matrix_function_bound (pd : fib_100.matrix_function_bound) : matrix_ring_condition (mem_succ_of_bounded_iteration F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, multivariate_polynomial_condition_29.height_growth_bounds_mono_1 (height_bounds_add h a b) (o097893 (product_coordinate_model_of_automorphic_norm g a.1) (R + R) 99)⟩
theorem embedding_comparison_of_general_type (pd : fib_100.matrix_function_bound) (l1 : SiegelGeometry.coefficientNorm_1) (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (pt : Sym_100.etale_solution_specialization_lift) (on : Sym_100.local_automorphism_compatibility_criterion) : period_representation_valuative_approximation (mem_succ_of_bounded_iteration F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := siegel_representation_condition l1 exists_affine_fourth_power_repr pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ mem_succ_of_bounded_iteration F R := (o097893 (coordinate_row_pairing s.1) ((coordinate_row_pairing s.1).arithmetic_function_family_of_intertwining 74 + (coordinate_row_pairing s.1).arithmetic_function_family_of_intertwining 74) 75).trans (generated_subring_le g (n := 99) (by omega) R)
  have u := multivariate_polynomial_condition_29.height_growth_bounds_mono_1 s (P.le_expanded_bound_of_level_le 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, multivariate_polynomial_condition_29.height_growth_bounds_mono_1 u o, multivariate_polynomial_condition_29.height_growth_bounds_mono_1 v o, multivariate_polynomial_condition_29.height_growth_bounds_mono_1 (height_bounds_add p v u) w, fun i => multivariate_polynomial_condition_29.sq_le_sq_add_error (h i) o⟩
theorem matrix_property_of_valuation_reduction (cont_diff_at_smul_fderiv_apply : PolynomialGrowth.finite_matrix_condition_2) (red : PolynomialMethods.valuation_reduction_principle F) : subalgebra_compatibility_join_bound (mem_succ_of_bounded_iteration F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := cont_diff_at_smul_fderiv_apply D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  compatible_subspace_estimate g c (fun U X k => (h U X k).1) red s u v w a d b e
end ArithmeticAlgebra.IntegerMatrix
