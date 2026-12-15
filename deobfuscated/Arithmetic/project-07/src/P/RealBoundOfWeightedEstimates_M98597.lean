module
public import P.TransformedConstantEstimate_M11501
public import P.TorusFourierSum_M54818

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
open w_arith.PolynomialMeasure_10.admissible_support_index

theorem real_bound_of_weighted_estimates (hQ : quadruple_weight_union_bound_and_swap) (hD : point_satisfies_system) (hC : absolute_value_measure_condition) (hS : weighted_quadruple_bound) (hT : quartic_relation_sum_bound_fin_four)
    (hU : finite_tuple_condition) (hN : product_circle_measure_bound) (hL : torus_measure_condition) (C : ℝ → ℝ) (hP : real_bound_condition_1 C) :
    measure_estimate_condition_1 (fun ε => 3 + 3 * C ε * 4 ^ ε) := by
  have hE := transformed_constant_estimate hQ hD hC hS hT hU C hP
  exact hL _ (hN _ hE) hE

end w_arith.PolynomialMeasure_10.dedekind_domain_field_condition_2
