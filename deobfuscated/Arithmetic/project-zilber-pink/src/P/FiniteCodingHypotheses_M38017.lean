import P.ExistsGluedResidueData_M36312

namespace w_arith.AllDegreesForm_1

structure FiniteCodingHypotheses : Prop where
  code : derivation_condition_3
  auxiliary_bivariate_family : local_approximation_of_integral_approximation
  denominator : bounded_common_denominator
  finite : polynomial_height_condition_53
  infinite : integral_frame_exp_coeff_bounds
  kernel : number_field_specialization_condition
  presentation_relation : arithmetic_polynomial_condition_80
  exists_uniform_affine_relation_bound : number_field_polynomial_height_condition_5
  extend : bounded_integral_lifts_of_frame_change
  value : integral_frame_specialization_condition
  generators : arithmetic_polynomial_of_height_specialization
  abelian_height_galois_bound : arithmetic_polynomial_lifting
  conductor : exists_taylor_substitution_congruent
  maximal : maximal_ideal_generators_of_mem_prime
  number_field_polynomial_condition_9 : arithmetic_polynomial_specialization
  power : arithmetic_matrix_of_polynomial_conditions
  symbol : arithmetic_polynomial_approximation
  arithmetic_polynomial_condition_23 : arithmetic_polynomial_interpolation
  exists_glued_residue_data : polynomial_conclusion_of_elimination_compat
  number_field_polynomial_condition_62 : taylor_substitution_linear_congruence
  normal : nonempty_bounded_integral_polynomial_data_1
  inverse : arithmetic_polynomial_descent
  parameter : arithmetic_polynomial_uniformity
  small : polynomial_height_bound_of_uniformity
  monomial : etale_inverse_coefficient_formula
  shift : arithmetic_polynomial_separation
  order : arithmetic_mv_polynomial_condition
  flag : polynomial_coefficient_condition_of_descent
  number_field_polynomial_condition_holds_17 : repeated_integral_tuple_data_nonempty
  presentation : polynomial_criterion_of_matrix_derivation_degree
  data : glued_residue_number_field_polynomial_hypothesis

theorem number_field_property_of_finite_coding (h : FiniteCodingHypotheses) : arithmetic_matrix_condition_4 :=
  have abelian_height_galois_bound := h.abelian_height_galois_bound h.exists_uniform_affine_relation_bound h.value
  h.data (h.presentation (h.presentation_relation h.code h.auxiliary_bivariate_family h.denominator h.finite h.infinite h.kernel) h.code h.extend) h.value
    abelian_height_galois_bound h.number_field_polynomial_condition_62
    (h.flag h.conductor
      (h.exists_glued_residue_data h.exists_uniform_affine_relation_bound (h.symbol h.exists_uniform_affine_relation_bound h.value (h.generators h.exists_uniform_affine_relation_bound h.value) abelian_height_galois_bound
        (h.power (h.number_field_polynomial_condition_9 h.maximal))) (h.arithmetic_polynomial_condition_23 h.exists_uniform_affine_relation_bound))
      h.normal h.inverse (h.shift (h.small h.parameter) h.monomial) h.order)
    h.number_field_polynomial_condition_holds_17

end w_arith.AllDegreesForm_1
