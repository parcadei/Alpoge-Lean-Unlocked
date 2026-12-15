import P.CoreParameterBound_M63966

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.dedekind_domain_field_condition_2

structure PolynomialTangentLaws : Prop where
  intermediate_field_of_pair : mv_polynomial_coefficient_condition_1
  inherit : polynomial_atlas_condition_6
  cramer : linear_system_solution_quot_size_bound
  tangent : polynomial_image_bound
  natural : coordinate_data_map_compatibility
  sizes : polynomial_elimination_condition_50
  index_property : polynomial_fiber_condition
  span : polynomial_image_condition
  equations : polynomial_coefficient_condition_13
  indexed_block_matrix : presentation_matrix_polynomial_identity_condition
  exists_curve_derivation_bound : polynomial_coefficient_bound
  values : polynomial_height_reduction_2
  etale : polynomial_degree_hypothesis
  model : height_reduction_of_bombieri_lang
  gate : auxiliary_power_growth
  holomorphic_family_compact_estimate : arithmetic_height_reduction_2

theorem height_estimate_of_bombieri_lang (t : PolynomialTangentLaws) (bounded : bombieri_lang_height_conjecture_1) : siegel_generator_step_growth_transfer :=
  t.holomorphic_family_compact_estimate t.etale (t.values (t.tangent bounded t.cramer) t.intermediate_field_of_pair t.natural t.sizes t.index_property)
      t.span t.index_property
    (t.model bounded t.inherit t.equations t.indexed_block_matrix t.exists_curve_derivation_bound t.natural) t.gate

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
