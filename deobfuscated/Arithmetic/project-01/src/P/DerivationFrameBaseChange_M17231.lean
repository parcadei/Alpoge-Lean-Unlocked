import P.NormKroneckerEqMul_M86950
import P.NormSqMulPowLeSumOfSquares_M00818
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.ValuedPolynomialEvaluation
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
open ArithmeticPolynomials_5
theorem finite_polynomial_growth_le (g : ℕ) : norm_sq_mul_pow_le_sum_of_squares g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.measure_singleton_eq_zero (le_iterate 0 g)
  flat_local_transfer_1 9 0 (Le.mul (Le.mul Le.exists_exponential_counting_parameters (Le.mul (Le.mul a a) (Le.add a Le.exists_exponential_counting_parameters))) (Le.add (Le.pow (Le.add a Le.exists_exponential_counting_parameters) a) Le.exists_exponential_counting_parameters))
theorem valuation_eval_degree_bound : number_field_valuation_condition_138 := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, eva_104, definable_exists_finite_coefficient_data⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, add_le_mul_add_div⟩ := exists_quartic_duplication_matrix f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (eva_104.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := add_le_mul_add_div a m (mul_comm a _ ▸ (definable_exists_finite_coefficient_data.up (Nat.le_mul_self g)).g_of_lefschetz_and_symmetric_operators)
  exact ⟨p, q, t1.trans (finite_polynomial_growth_le g), r1.trans (finite_polynomial_growth_le g), r2, t2⟩
theorem derivation_frame_base_change : independent_multiples_small_span_bound := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, add_le_mul_add_div⟩ := exists_quartic_duplication_matrix f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, box_integer_coordinates (r1.trans (finite_polynomial_growth_le g)), r2, fun γ m e e0 h => (add_le_mul_add_div γ m (independent_tuple_derivation_criterion f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (complex_scalar_tuple_condition.cont_diff_and_polynomial_of_linear_generators d1) d2 e0 h)).imp
    fun _ p => ⟨box_integer_coordinates (p.1.trans (finite_polynomial_growth_le g)), p.2⟩⟩
end ValuedPolynomialAlgebra.ValuedPolynomialEvaluation
