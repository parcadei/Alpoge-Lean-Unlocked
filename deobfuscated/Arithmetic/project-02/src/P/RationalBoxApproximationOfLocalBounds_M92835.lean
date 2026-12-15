import P.ValuationCriterionOfPolynomialBounds_M59996
import P.AckermannPrimePowerWindow_M90424
import P.ModelLiftingPrinciples_M62453
import P.AbelianHeightGaloisBound_M74468

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open DenseRationalPlaceSystem

theorem rational_box_approximation_of_local_bounds (p : ModelLiftingPrinciples) (s : ArithmeticHypotheses) (filtered_piece_le_homogeneous_image : weighted_power_valuation_bound) :
    (LogarithmicHeights_1.genus_degree_height_condition → denominator_number_field_valuation_condition) ∧ (LogarithmicHeights_1.logarithmic_bound_condition_3 → number_field_valuation_condition_16) :=
  have c := Curves_1.model_lifting_principles_1
  have h := degree_height_condition_mono p s absolute_value_condition_6 c.number_field_polynomial_data_3 (c.polynomial_degree_eq finite_polynomial_statement absolute_value_condition_6
    (number_field_absolute_estimate finite_polynomial_statement absolute_value_condition_6) c.number_field_polynomial_data_3 (c.number_field_polynomial_eq finite_polynomial_statement)
    (c.number_field_absolute_value_eq finite_polynomial_statement) c.dedekind_number_field_data) filtered_piece_le_homogeneous_image ackermann_prime_power_window genus_bound_le_combined
  ⟨fun v => h.1 v (fun g => ack 16 (g + 5)) iterated_jump_le_ack,
    fun v => h.2 v (fun g => ack 16 (g + 5)) iterated_jump_le_ack⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
