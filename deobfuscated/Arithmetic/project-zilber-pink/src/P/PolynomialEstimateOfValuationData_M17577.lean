import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.PairOfLieWeightReduction_M81729

set_option autoImplicit false
namespace finite_scale_index.indexed_polynomial_row
variable (S : DerivationEmbeddingInvariance)
def arithmetic_core_condition_2 : Prop := Ext S → linearized_chart_valuation_condition → polynomial_relation_condition_18 → pair_of_lie_weight_reduction → minimal_polynomial_prime_condition S → number_field_valuation_condition_65 S
theorem polynomial_estimate_of_valuation_data (x : Ext S) (ty : linearized_chart_valuation_condition) (exists_rational_intertwiner_of_weight_vanishing : global_valuation_condition_1 S) (is : square_corner_polynomial_hypothesis S) (rk : number_field_valuation_condition_65 S) (co : bounded_hypersurface_condition_2) (en : number_field_valuation_condition_101 S) (pa : number_field_local_bound_4 S) (re : arithmetic_valuation_of_modular_divisibility S)
    (a : integral_polynomial_hypothesis.valuation_condition_of_ext S) (b : integral_polynomial_hypothesis.place_condition_of_ext_and_valuation S) (c : integral_polynomial_hypothesis.valuation_and_frame_transfer S) (d : integral_polynomial_hypothesis.continuous_measure_condition_2 S) (e : integral_polynomial_hypothesis.subgroup_polynomial_list_bounds_of_valuations S) (f : integral_polynomial_hypothesis.scalar_extension_of_polynomial_complexity S) (g : integral_polynomial_hypothesis.number_field_valuation_compatibility_2 S)
    (h : integral_polynomial_hypothesis.finite_variable_polynomial_coefficient_condition S) (i : integral_polynomial_hypothesis.integral_differential_of_valuation_hypotheses S) : E.polynomial_bound_in_finrank_and_height S :=
  have j := integral_polynomial_hypothesis.polynomial_matrix_induction_step S a b c d e f g h i x rk ty
  re x ty exists_rational_intertwiner_of_weight_vanishing j.1 (pa is j.2 co en)
end finite_scale_index.indexed_polynomial_row
