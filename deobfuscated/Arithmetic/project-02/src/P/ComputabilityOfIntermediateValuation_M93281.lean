import P.ComputableGrowthFunction_M38071
import P.ValuationCriterionOfPolynomialBounds_M59996
import P.ModelLiftingPrinciples_M62453
import P.AbelianHeightGaloisBound_M74468
import P.ModelLiftingPrinciples_M15044

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
open DenseRationalPlaceSystem w_arith.V.EffectiveForm_1

theorem computability_of_intermediate_valuation (p : ModelLiftingPrinciples) (s : ArithmeticHypotheses) (filtered_piece_le_homogeneous_image : weighted_power_valuation_bound) : computable_growth_with_valuation_bounds := by
  have c := Curves_1.model_lifting_principles_1
  have h := (degree_height_condition_mono p s absolute_value_condition_6 c.number_field_polynomial_data_3 (c.polynomial_degree_eq finite_polynomial_statement absolute_value_condition_6
    (number_field_absolute_estimate finite_polynomial_statement absolute_value_condition_6) c.number_field_polynomial_data_3 (c.number_field_polynomial_eq finite_polynomial_statement)
    (c.number_field_absolute_value_eq finite_polynomial_statement) c.dedekind_number_field_data) filtered_piece_le_homogeneous_image (G := polynomial_submodule_integrality_condition.iterated_degree_bound_2)
    (Variants_1.residue_model_polynomial_vector_condition.MinimalPolynomial_1.computability_principle_1.1.prime_power_window_iterate_jump_1 3) fun _ => le_rfl).1 polynomial_submodule_integrality_condition.uniform_bound_of_galois_measure.2.2.1
  have eq : computable_growth_function = jump_1^[11] polynomial_submodule_integrality_condition.iterated_degree_bound_2 := by
    rw [computable_growth_function, polynomial_submodule_integrality_condition.iterated_degree_bound_2, V.EffectiveHeightBounds.field_computation_bound, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump_1^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact MinimalPolynomialBounds.bound_index.computable_prime_zero_specialization _ ih
  rw [computable_growth_with_valuation_bounds, eq]
  exact ⟨all _ polynomial_submodule_integrality_condition.uniform_bound_of_galois_measure.2.1 11, h _ fun _ => le_rfl⟩

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
