import P.PolynomialIdentityWitness_M99309

namespace w_arith.SmoothCurve_1

structure ValuationGrowthHypotheses : Prop extends SlopeComparisonHypotheses, WeightedLevelHypotheses where
  absolute_value_condition_24 : bounded_sum_absolute_value_extension_condition
  frobenius_lift_approximation : witt_growth_condition

theorem IntegralMatrixFieldLaws.valuation_growth_of_auxiliary_bounds (s : IntegralMatrixFieldLaws) (b : SlopeComparisonHypotheses) : ValuationGrowthHypotheses := ⟨b, s.top b, s.extension_valuation_eq b, s.geometric_valuation_eq b⟩

def modular_generator_bound_1 : Prop := ValuationGrowthHypotheses → PolynomialIdentityWitness
def core_local_condition_1 : Prop := ValuationGrowthHypotheses → PolynomialIdentityWitness → BoxMeasureSpace
def arithmetic_hypothesis_7 : Prop := ValuationGrowthHypotheses → BoxMeasureSpace → archimedean_bound_condition_3
def geometric_hypothesis_2 : Prop := ValuationGrowthHypotheses → absolute_value_comparison_3
def ring_of_integers_condition : Prop := ValuationGrowthHypotheses → valuation_extension_condition_2
def kobayashi_chain_of_valuation_growth : Prop := ValuationGrowthHypotheses → ProjectiveKobayashiChain
def degree_hypothesis : Prop := ValuationGrowthHypotheses → archimedean_bound_condition_3 → ProjectiveKobayashiChain → laurent_embedding_iff_pair_size_le_one
def local_bound_condition_2 : Prop := ValuationGrowthHypotheses → valuation_extension_condition_2 → ProjectiveKobayashiChain → absolute_height_condition_3
def local_bound_condition_4 : Prop := ValuationGrowthHypotheses → valuation_extension_condition_2 → nonarchimedean_bound_condition_2
def global_bound_condition : Prop := ValuationGrowthHypotheses → valuation_extension_condition_2 → ProjectiveKobayashiChain → nonarchimedean_bound_condition_2 → chart_fiber_condition
def height_comparison_condition_4 : Prop := ValuationGrowthHypotheses → valuation_extension_condition_2 → ProjectiveKobayashiChain → nonarchimedean_bound_condition_2 → chart_fiber_condition → local_absolute_value_bound_1
def boundedness_condition_6 : Prop := ValuationGrowthHypotheses → global_place_condition_2
def auxiliary_hypothesis_5 : Prop := ValuationGrowthHypotheses → absolute_height_hypothesis_3
def number_field_abs_of_growth_and_height : Prop := ValuationGrowthHypotheses → absolute_height_hypothesis_3 → number_field_absolute_value_condition_16
def degree_condition : Prop := ValuationGrowthHypotheses → number_field_norm_condition_2
def degree_growth_condition_1 : Prop := ValuationGrowthHypotheses → archimedean_comparison_condition
def uniformity_hypothesis_3 : Prop := ValuationGrowthHypotheses → archimedean_bound_condition_3 → absolute_value_comparison_3 → valuation_extension_condition_2 → global_place_condition_2 → sharp_mordell_conjecture_4
def finiteness_condition_6 : Prop := ValuationGrowthHypotheses → number_field_absolute_value_condition_16 → number_field_norm_condition_2 → archimedean_comparison_condition → curve_base_change_condition
def compatibility_hypothesis_2 : Prop := ValuationGrowthHypotheses → absolute_value_comparison_3 → ProjectiveKobayashiChain → laurent_embedding_iff_pair_size_le_one → absolute_height_condition_3 → local_absolute_value_bound_1 →
  global_place_condition_2 → sharp_mordell_conjecture_6
def reduction_condition_6 : Prop := ValuationGrowthHypotheses → archimedean_comparison_condition → curve_base_change_condition → sharp_mordell_conjecture_6 → sharp_mordell_conjecture_5

structure ModularIndependenceHypotheses : Prop where
  modular_linear_independence_2 : modular_generator_bound_1
  box_space_of_identity : core_local_condition_1
  absolute_value_of_box_space : arithmetic_hypothesis_7
  number_field_of_growth_1 : geometric_hypothesis_2
  ring_of_integers_condition_6 : ring_of_integers_condition
  kobayashi_chain_of_growth : kobayashi_chain_of_valuation_growth
  valuation_growth : degree_hypothesis
  absolute_value_of_chain : local_bound_condition_2
  valuation_of_powers : local_bound_condition_4
  prime_ideal_of_chain : global_bound_condition
  finite_valuation_of_prime : height_comparison_condition_4
  field_of_growth : boundedness_condition_6
  structural_bound : auxiliary_hypothesis_5
  core_condition_21 : number_field_abs_of_growth_and_height
  intermediate_integrality_of_growth : degree_condition
  curve_condition : degree_growth_condition_1
  local_growth : uniformity_hypothesis_3
  global_growth : finiteness_condition_6
  curve_data_condition : compatibility_hypothesis_2
  growth_comparison_2 : reduction_condition_6

structure NumberFieldExtensionHypotheses : Prop where
  sharp_mordell_conjecture_holds_1 : sharp_mordell_conjecture_4
  sharp_mordell_conjecture_holds_3 : curve_base_change_condition
  sharp_mordell_conjecture_holds : sharp_mordell_conjecture_6
  absolute_value_condition_95 : sharp_mordell_conjecture_5
  finite_field_data : archimedean_comparison_condition

theorem ModularIndependenceHypotheses.top (s : ModularIndependenceHypotheses) (b : ValuationGrowthHypotheses) : NumberFieldExtensionHypotheses :=
  have branch' := s.modular_linear_independence_2 b
  have h_loc_8191 := s.box_space_of_identity b branch'
  have h_loc_1314 := s.absolute_value_of_box_space b h_loc_8191
  have h_loc_14186 := s.number_field_of_growth_1 b
  have h_loc_9813 := s.ring_of_integers_condition_6 b
  have fderiv_eval_eq_sum_pderiv_1 := s.kobayashi_chain_of_growth b
  have h_loc_1775 := s.valuation_growth b h_loc_1314 fderiv_eval_eq_sum_pderiv_1
  have h_loc_17002 := s.absolute_value_of_chain b h_loc_9813 fderiv_eval_eq_sum_pderiv_1
  have h_loc_21875 := s.valuation_of_powers b h_loc_9813
  have h_loc_2499 := s.prime_ideal_of_chain b h_loc_9813 fderiv_eval_eq_sum_pderiv_1 h_loc_21875
  have h_loc_15099 := s.finite_valuation_of_prime b h_loc_9813 fderiv_eval_eq_sum_pderiv_1 h_loc_21875 h_loc_2499
  have h_loc_5988 := s.field_of_growth b
  have h_loc_9200 := s.structural_bound b
  have h_loc_12925 := s.core_condition_21 b h_loc_9200
  have h_loc_20805 := s.intermediate_integrality_of_growth b
  have h_loc_22794 := s.curve_condition b
  have h_loc_12683 := s.local_growth b h_loc_1314 h_loc_14186 h_loc_9813 h_loc_5988
  have h_loc_24999 := s.global_growth b h_loc_12925 h_loc_20805 h_loc_22794
  have h_loc_23020 := s.curve_data_condition b h_loc_14186 fderiv_eval_eq_sum_pderiv_1 h_loc_1775 h_loc_17002 h_loc_15099
    h_loc_5988
  have h_loc_348 := s.growth_comparison_2 b h_loc_22794 h_loc_24999 h_loc_23020
  ⟨h_loc_12683, h_loc_24999, h_loc_23020, h_loc_348, h_loc_22794⟩

end w_arith.SmoothCurve_1
