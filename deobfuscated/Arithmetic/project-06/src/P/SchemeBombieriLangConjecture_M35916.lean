import P.ModelLiftingPrinciples_M14803
import P.ArithmeticPolynomialPrinciple_M35633
import P.LogarithmicComplexityEstimate_M90569

namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 w_arith.V w_arith.V.number_field_polynomial_2

theorem explicit_log_growth_bound :
    exponent_error_bound (fun n β _ => tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] n β + 1) ^ 5)) fun n β d L =>
      tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] n β + 1) ^ 5) *
        (d * (1 + Real.log d) ^ tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] n β + 1) ^ 5) + L) + d := by
  have frames := FieldPointFunctor.arithmetic_polynomial_principle
  unfold FieldPointFunctor.dual_number_arithmetic_polynomial_condition at frames
  have h := valuation_upper_bound_holds absolute_value_duality_laws.exists_finsupp_finite_place_exponents growth_duality_hypotheses_of_size_bounds.reg growth_duality_hypotheses_of_size_bounds.linear growth_duality_hypotheses_of_size_bounds.dependent _ _
    (logarithmic_complexity_estimate height_induction_hypotheses.bounded valuation_growth_of_auxiliary_bounds.root frames)
  beta_reduce at h
  exact h

theorem logarithmic_bounds : logarithmic_bound_condition_3 ∧ genus_log_degree_height_error ∧ uniform_error_with_log_degree_bound :=
  number_field_condition_conjunction valuation_growth_of_auxiliary_bounds model_lifting_principles_1 (fun n β => tower_1 3 (10 ^ 15 * (iterated_growth_bound (CoprimeSumHypotheses.power_growth_bound 0)^[9] n β + 1) ^ 5))
    (fun g => by rw [rational_family_bound]) explicit_log_growth_bound

theorem finite_index_condition_59 : logarithmic_bound_condition_3 := logarithmic_bounds.1

theorem number_field_subextension_property : genus_log_degree_height_error := logarithmic_bounds.2.1

theorem intermediate_field_log_bound : uniform_error_with_log_degree_bound := logarithmic_bounds.2.2

theorem scheme_bombieri_lang_conjecture : SchemeSetting_1.bombieri_lang_conjecture_6 := bombieri_lang_of_log_bound intermediate_field_log_bound

end w_arith.LogarithmicHeights_1
