import P.BoundedOfDegreeAndCoeffs_M87751
import P.EventuallyAndOfFieldExtensions_M02356
import P.NegMulErrorBound_M09234

set_option autoImplicit false

namespace differentiable_function_integral_estimate.G
open SiegelGeometry PolynomialMatrix_4 PolynomialMatrix_4.G

theorem refined_degree_bound (p1 : scalar_extension_condition_1.scaled_corrections_mem_valuation_subring) : H.absolute_value_growth_function_condition (exists_ring_maps_with_nilpotent_images 20) :=
  degree_bound_of_factorial_le p1 (w_arith.FieldPointFunctor.polynomial_log_height_bound_of_uniform_bounds w_arith.AllDegreesForm_1.height_bound_with_error.number_field_extension_property_4 _ w_arith.FieldPointFunctor.arithmetic_polynomial_principle) fun Z int_109 => by
    have e : ∀ x, AbcStatement_1.tower_1 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) int_109
    beta_reduce
    rw [e]
    repeat' first | exact Le.measure_singleton_eq_zero (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le | apply Le.max | apply Le.fg_adjoin_and_is_transcendence_basis | apply le_predicate_div_of_le) | exact Le.exists_exponential_counting_parameters

theorem number_field_of_differential_lattice (h0 : is_admissible_matrix.galois_equivariant_correspondence_growth.integral_differential_tensor_lattice) : H.height_le_mul_field_constant_add_finrank := fun g M l R f =>
  have hM : M ≤ R := (le_expansion 95 M).trans f.1
  (ArithmeticMatrixBounds.period_field_bound_of_level_divisibility h0 (l.indexed_integral_expression.mono hM) f.2 l.1 hM (l.dvd_of_eval_norm_le (N.matrix_bound_pos _ g)
    (up (number_bound_le compatible_finite_matrix_operators (Ari_100.exi_138 g) (Nat.le_add_right _ _) (exists_uniform_auxiliary_threshold (Ari_100.exi_138 g)))))).mono (up le_rfl)

theorem exists_inverse_with_denominator_1 (h : is_admissible_matrix.galois_equivariant_correspondence_growth.matrix_induction_weight_balance 7) : H.integral_form_condition := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end differentiable_function_integral_estimate.G
