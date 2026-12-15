import P.NumberFieldSchemeCriterion_M28852
import P.LogAbsDiscrNonneg_M82060
import P.IntermediateFieldReindexedBound_M53072
import P.RealLogEstimate_M26293

namespace w_arith.HeightOneArithmetic
open w_arith.V w_arith.LogarithmicHeights_1

theorem real_logarithm_estimate : multivariate_polynomial_hypothesis_12 := field_and_log_implications.2 finite_index_condition_59

theorem intermediate_number_field_property_2 : intermediate_field_growth_condition_5 := by
  have lang := number_field_subextension_property
  unfold genus_log_degree_height_error at lang
  have h := intermediate_field_reindexed_bound lang
  beta_reduce at h
  exact h

theorem real_log_estimate_4 : intermediate_number_field_property_5 :=
  polynomial_ring_condition_holds NumberFieldNorms.polynomial_bound_le_vojta_index_bound number_field_polynomial_2.real_log_estimate_8

theorem logarithmic_inequality : subextension_growth_condition := bivariate_polynomial_condition_holds valuation_growth_of_auxiliary_bounds.exists_finsupp_finite_place_exponents _ _ real_log_estimate_4

end w_arith.HeightOneArithmetic
