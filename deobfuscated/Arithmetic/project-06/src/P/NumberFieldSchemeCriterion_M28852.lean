import P.SchemeBombieriLangConjecture_M35916
import P.ModelLiftingPrinciples_M15573
import P.PowLeTowerAdd_M31949

namespace w_arith.NumberFieldNorms
open w_arith.V w_arith.LogarithmicHeights_1

theorem number_field_scheme_criterion : effective_vojta_with_iteration_bound := by
  have h := valuation_condition_of_model_lifting model_lifting_principles_1 _ _ explicit_log_growth_bound
  beta_reduce at h
  have closed := (number_field_valuation_criterion_3 (norm_valuation_extension valuation_growth_of_auxiliary_bounds.power_growth_bound)).2
  unfold weierstrass_scale_spec at closed
  exact closed h

theorem arithmetic_geometry_condition_holds : effective_vojta_height_bound := (combined_number_field_bounds model_lifting_principles_1).2.2 number_field_scheme_criterion

theorem polynomial_bound_le_vojta_index_bound (g j : ℕ) : number_field_polynomial_2.combined_growth_factorial_bound g j ≤ number_field_polynomial_2.vojta_index_bound g j :=
  finite_place_norm_condition valuation_growth_of_auxiliary_bounds.power_growth_bound g j

end w_arith.NumberFieldNorms
