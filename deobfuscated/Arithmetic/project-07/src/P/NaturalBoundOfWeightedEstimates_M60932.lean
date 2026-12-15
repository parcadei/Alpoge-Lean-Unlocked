module
public import P.RealBoundOfWeightedEstimates_M98597
public import P.RealBoundOfFiniteCoordinateBound_M21340

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.FiniteIndexSet
open w_arith.PolynomialMeasure_10.admissible_support_index

theorem natural_bound_of_weighted_estimates (hQ : quadruple_weight_union_bound_and_swap) (hD : point_satisfies_system) (hC : absolute_value_measure_condition) (hS : weighted_quadruple_bound)
    (hT : quartic_relation_sum_bound_fin_four) (hU : finite_tuple_condition) (hP : real_bound_of_finite_coordinate_bound) (hM : index_cardinality_bound) (K : ℕ → ℕ)
    (hK : finite_coordinate_bound_2 K) :
    finite_index_bound fun n => ⌈3 + 3 * (K ⌈1 / (1 / ((n : ℝ) + 1))⌉₊ : ℝ) * 4 ^ (1 / ((n : ℝ) + 1))⌉₊ :=
  hM _ (transformed_constant_estimate hQ hD hC hS hT hU _ (hP K hK))

end w_arith.PolynomialMeasure_10.FiniteIndexSet
