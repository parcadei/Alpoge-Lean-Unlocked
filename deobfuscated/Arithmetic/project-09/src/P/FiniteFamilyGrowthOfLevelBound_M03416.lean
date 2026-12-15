import P.IntermediateFieldIntegrality_M98974
import P.ComputableLevelBound_M11137

namespace w_arith.E.ValuationOperatorBounds

theorem finite_family_growth_of_level_bound (h1 : intermediate_field_integrality_27) (h2 : witt_auxiliary_polynomial_of_elimination) (h3 : parameter_shift_of_witt_auxiliary_polynomial) (h4 : polynomial_action_condition_1) (h5 : auxiliary_condition_10) :
    finite_family_growth_condition_1 dependent_of_analytic_membership level_bound auxiliary_scale := by
  intro l
  have hc : weighted_sum_strict_inequality_witness 2 4 isa_101 (level_bound l) l := h1 2 4 bounded_constant tot_100 (by norm_num [bounded_constant]) (by norm_num [bounded_constant, tot_100]) l
  exact h5 (isa_101 + 2) (level_bound l) l _ (h3 isa_101 (level_bound l) l (h2 2 3 isa_101 (level_bound l) l hc)) (h4 _ _)

theorem computability_of_polynomial_bounds (h1 : intermediate_field_integrality_27) (h2 : witt_auxiliary_polynomial_of_elimination) (h3 : parameter_shift_of_witt_auxiliary_polynomial) (h4 : polynomial_action_condition_1) (h5 : auxiliary_condition_10) : finite_arithmetic_family_condition_1 :=
  ⟨dependent_of_analytic_membership, level_bound, auxiliary_scale, computable_level_bound, computable_natural_bound, finite_family_growth_of_level_bound h1 h2 h3 h4 h5⟩

end w_arith.E.ValuationOperatorBounds
