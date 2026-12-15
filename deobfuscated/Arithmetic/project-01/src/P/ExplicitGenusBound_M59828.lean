import P.ArithmeticPolynomialPrinciple_M35633
import P.ExistsSmallEntryOfTriangleSumLe_M61505

set_option autoImplicit false

namespace ArithmeticPolynomial_2
open w_arith.FieldPointFunctor

theorem explicit_genus_bound : polynomial_log_height_bound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, AbcStatement_1.tower_1 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := polynomial_log_height_bound_of_uniform_bounds w_arith.AllDegreesForm_1.height_bound_with_error.number_field_extension_property_4 _ arithmetic_polynomial_principle
  simp only [three] at h
  exact h

theorem arithmetic_polynomial_estimate_11 : erdos_szemeredi_conjecture := arithmetic_degree_bound_holds explicit_genus_bound

theorem number_field_finite_set_bound_3 : binary_map_point_card_bound := finite_number_field_bound_1 explicit_genus_bound

theorem weierstrass_number_field_estimate_3 : elliptic_torsion_finset_card_bound := weierstrass_arithmetic_bound explicit_genus_bound

theorem number_field_extension_estimate : binary_map_height_lower_bound := number_field_degree_condition_33 explicit_genus_bound

end ArithmeticPolynomial_2
