module
public import P.MultiplicativeMajorantFamily_M90256

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual

structure WittCoordinateRelations : Prop where
  dual_valued_subfield_condition : Dual.gram_sum_zero_base_change
  dual_intermediate_valuation_restriction : Dual.intermediate_valuation_restriction
  dual_finite_matrix_property : Dual.product_evaluation_congr
  dual_valuation_polynomial : Dual.is_valuation_extension
  dual_integral_valuation : Dual.subfield_valuation_compatibility
  dual_analytic_derivative_bound : Dual.local_section_derivative_bound
  dual_valuation_criterion : Dual.weighted_extension_compatibility
  dual_intermediate_valuation : Dual.valuation_unit_denominator
  dual_valuation_property : Dual.bounded_rational_representation_1
  dual_intermediate_valuation_1 : Dual.lifted_basis_of_integral_valuation_presentation
  dual_valuation_property_1 : Dual.integral_presentation_of_lifted_basis
  dual_intermediate_field_valuation : Dual.integral_dual_tangent_family_criterion
  dual_extension_valuation_criterion : Dual.dual_tangent_integrality
  stable_lift_of_double_jump : Dual.weighted_valuation_extension_condition_1
  dual_polynomial_valuation : Dual.subfield_valuation_restriction_condition
  digits : Dual.CommonMeasureFamily
  dual_power_nonresonance : Dual.power_nonresonance
  dual_valuation_polynomial_criterion : Dual.is_valuation_preserving
  lift : Dual.Lift
  dual_valued_extension : Dual.intermediate_field_valuation_condition_16
  dual_prime_index_property : Dual.weighted_local_height_le_base_change
  dual_extended_valuation : Dual.extension_product_bound
  dual_intermediate_valuation_2 : Dual.weighted_valuation_extension
  dual_finite_field_property : Dual.weighted_intermediate_valuation_condition_1
  dual_valued_subspace_axioms : Dual.ValuedSubspaceAxioms
  dual_prime_condition : Dual.section_frame_dedekind_field_condition
  dual_intermediate_field : Dual.section_frame_local_dedekind_condition
  dual_finsupp_independence : Dual.unique_common_extension
  dual_galois_property : Dual.fixed_field_compositum_condition
  dual_finset_linear_independence : Dual.equivariant_embedding_condition
  commutator : Dual.independent_embeddings_twist_condition
  dual_intermediate_field_bound : Dual.dedekind_arithmetic_condition
  dual_additive_lattice_condition : Dual.additive_lattice_condition
  dual_intermediate_measure : Dual.dual_tangent_base_change
  dual_integrality_1 : Dual.number_field_point_condition
  dual_finite_measure : Dual.archimedean_height_product_formula
  dual_integral_subgroup_condition : Dual.integral_subgroup_condition
  dual_polynomial_continuity_condition : Dual.padic_subfield_polynomial_continuity
  dual_extends_number_field_embedding : Dual.extends_number_field_embedding
  discriminant_and_growth_bounds : Dual.proper_flat_model_field_range_extension
  dual_dedekind_condition : Dual.valuation_realizes_local_ring
  dual_number_field_valuation : Dual.dedekind_localization_condition
  dual_dedekind_property : Dual.ideal_factorization_condition_7
  dual_number_field_extension : Dual.dedekind_domain_ideal_condition
  dual_dedekind_property_2 : Dual.valuation_power_bound_1
  dual_number_field_condition : Dual.number_ring_extension_condition
  dual_dedekind_extension_property : Dual.fractional_ideal_norm_bound
  compare : Dual.operator_matrix_transport_and_adjoint
  dual_has_class_group_bound : Dual.has_class_group_bound
  dual_adjoin_property : Dual.fractional_ideal_condition_7
  dual_matrix_continuity : Dual.number_field_fractional_ideal_condition
  dual_finite_matrix_condition : Dual.translated_frame_preservation
  dual_intermediate_polynomial_property : Dual.derivation_rank_realization
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : Dual.DifferentialCoordinateSystem
  dual_integrality_2 : Dual.ded_100
  dual_dedekind_criterion : Dual.exists_shift_equiv_preserving_series_sum
  complex_lattice_vector_2 : Dual.theta_translation_law
  dual_polynomial_continuity : Dual.ideal_norm_bound_3
  dual_intermediate_field_continuity : Dual.theta_structure_condition
  dual_natural_number_condition : Dual.nsmul_surjective_and_card_ker_1
  dual_residue_matrix : Dual.theta_fixed_field_criterion
  dual_modular_matrix_condition : Dual.theta_lattice_bounds
  dual_arithmetic_geometry : Dual.embedding_stabilizer_condition
  dual_intermediate_integrality : Dual.fractional_ideal_condition_3
  dual_intermediate_field_geometry : Dual.dedekind_ideal_condition_25
  dual_intermediate_continuity : Dual.exceptional_polynomial_height_bound
  dual_ideal_norm_bound : Dual.ideal_norm_bound
  torsion_coordinate_value : Dual.uniform_multiple_field_point_existence
  dual_field_algebra_property : Dual.field_point_condition_map
  dual_regular_model_uniqueness : Dual.regular_model_uniqueness
  exists_uniform_affine_relation_bound : Dual.derivation_iterate_bound
  small : Dual.projective_point_field_condition

def ring_relation_condition_1 : Prop := ∃ R C, dedekind_uniform_bounds R C

def additive_valuation_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → valuation_tuple_bound_1 → independent_triple_embedding_compatibility → FreeRing → valued_field_lifting_condition_1 → valuation_lift_with_prescribed_residue → SemilinearNormComparison
def ring_structure_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → independent_triple_embedding_compatibility → valued_field_lifting_condition_1 → intermediate_field_valuation_condition_1 → valued_extension_condition_2 → rational_exponent_condition
def ring_extension_condition_5 : Prop :=
  WittCoordinateRelations → ResidueMetricCompatibility → dedekind_model_condition_2 → valuation_ring_realization → exists_smooth_place_preserved_by_endomorphism
def ring_polynomial_condition : Prop :=
  WittCoordinateRelations → independent_triple_subfield_valuation_condition → chart_index_type → valuation_lift_with_prescribed_residue
def row_add_invariance_criterion : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → chart_index_type → independent_triple_embedding_compatibility → FreeRing → valued_field_lifting_condition_1 → valuation_model_condition → independent_triple_of_composition → intermediate_field_valuation_condition_1 → valuation_tower_compatibility_4
def ring_element_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → ResidueMetricCompatibility → independent_embeddings_with_field_point → arithmetic_lattice_condition
def ring_map_condition : Prop :=
  WittCoordinateRelations → laurent_embedding_valuation_comparison
def ring_condition_11 : Prop :=
  WittCoordinateRelations → independent_triple_subfield_valuation_condition → valuation_tuple_bound_1 → independent_triple_embedding_compatibility → FreeRing → relative_valuation_condition
def ring_condition : Prop :=
  WittCoordinateRelations → relative_valuation_condition → independent_triple_valuation_descent_condition
def ring_extension_property : Prop :=
  WittCoordinateRelations → laurent_embedding_valuation_comparison → relative_valuation_bound_2
def ring_extension_condition_1 : Prop :=
  WittCoordinateRelations → independent_triple_valuation_condition → valuation_tuple_bound_1
def ring_identity_condition : Prop :=
  WittCoordinateRelations → independent_triple_valuation_condition
def ring_hypothesis : Prop :=
  WittCoordinateRelations → valuation_ring_realization
def ring_extension_condition_2 : Prop :=
  WittCoordinateRelations → exists_smooth_place_preserved_by_endomorphism → scaled_valuation_realizing_subalgebra → CompatibleThresholdExtension → number_field_ideal_condition_23 → intermediate_field_valuation_principle → affine_model_field_realization
def tag_angle_of_witt_and_residue : Prop :=
  WittCoordinateRelations → ResidueMetricCompatibility → tag_angle_condition
def witt_coordinate_ring_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → intermediate_field_valuation_condition_1 → fraction_generator_specialization_condition
def ring_condition_8 : Prop :=
  WittCoordinateRelations → number_field_ideal_condition_23 → exists_nonzero_smooth_multiplier
def ring_ideal_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → intermediate_field_valuation_condition_1 → independent_triple_valuation_descent_condition → laurent_embedding_valuation_comparison → simultaneous_prime_power_fiber_scaling → relative_valuation_bound_2 → independent_triple_membership_transfer
def ring_compatibility_condition_1 : Prop :=
  WittCoordinateRelations → independent_triple_subfield_valuation_condition
def ring_product_condition : Prop :=
  WittCoordinateRelations → valuation_tuple_bound_1 → valuation_model_condition
def ring_condition_2 : Prop :=
  WittCoordinateRelations → independent_triple_subfield_valuation_condition → independent_triple_embedding_compatibility → FreeRing
def ring_sum_condition : Prop :=
  WittCoordinateRelations → FreeRing → valued_field_lifting_condition_1
def separability_condition : Prop :=
  WittCoordinateRelations → independent_triple_valuation_condition → independent_triple_embedding_compatibility
def ring_compatibility_condition : Prop :=
  WittCoordinateRelations → valuation_tuple_bound_1 → independent_triple_embedding_compatibility → FreeRing → independent_triple_of_composition
def ring_hypothesis_1 : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → chart_index_type → independent_triple_embedding_compatibility → FreeRing → valuation_model_condition → independent_triple_valuation_descent_condition → intermediate_field_valuation_condition_1 → independent_triple_membership_transfer →
  SemilinearNormComparison → valuation_tower_compatibility_4 → rational_exponent_condition → intermediate_field_valuation_principle
def ring_extension_condition : Prop :=
  WittCoordinateRelations → PadicClosureEmbedding
def ring_hypothesis_2 : Prop :=
  WittCoordinateRelations → PadicClosureEmbedding → finite_valuation_extensions → scaled_valuation_realizing_subalgebra
def witt_coordinate_ring_condition_1 : Prop :=
  WittCoordinateRelations → ResidueMetricCompatibility
def ring_comparison_condition : Prop :=
  WittCoordinateRelations → valuation_extension_hypothesis_4 → ResidueMetricCompatibility → independent_triple_valuation_condition → compatible_field_point_functor_of_flat_model
def ring_power_condition : Prop :=
  WittCoordinateRelations → is_dedekind_order_2
def ring_unit_condition : Prop :=
  WittCoordinateRelations → is_dedekind_order_2 → valuation_extension_hypothesis_4 → independent_embeddings_with_field_point
def ring_condition_1 : Prop :=
  WittCoordinateRelations → tag_angle_condition → arithmetic_lattice_condition → compatible_field_point_functor_of_flat_model → fraction_generator_specialization_condition → ring_relation_condition_1 → CompatibleThresholdExtension
def ring_scalar_condition : Prop :=
  WittCoordinateRelations → number_field_ideal_condition_23
def ring_condition_9 : Prop :=
  WittCoordinateRelations → affine_model_ideal_condition
def ring_equation_condition : Prop :=
  WittCoordinateRelations → affine_model_height_bound_of_coeff_control
def witt_relation_ring_hypothesis : Prop :=
  WittCoordinateRelations → independent_triple_valuation_condition → valuation_extension_hypothesis_4 → intermediate_field_valuation_condition_1
def has_adic_valuation : Prop :=
  WittCoordinateRelations → torus_place_compatibility
def ring_coefficient_condition : Prop :=
  WittCoordinateRelations → laurent_embedding_valuation_comparison → torus_place_compatibility → simultaneous_prime_power_fiber_scaling
def ring_factor_condition : Prop :=
  WittCoordinateRelations → independent_triple_valuation_condition → valuation_extension_hypothesis_4
def ring_specialization_condition : Prop :=
  WittCoordinateRelations → independent_triple_subfield_valuation_condition → chart_index_type
def ring_reduction_condition : Prop :=
  WittCoordinateRelations → valued_extension_condition_2
def ring_structure_condition_1 : Prop :=
  WittCoordinateRelations → finite_valuation_extensions
def ring_extension_condition_4 : Prop :=
  WittCoordinateRelations → dedekind_model_condition_2
def lang_silverman_bound_of_witt_and_ideal_data : Prop := WittCoordinateRelations → affine_model_field_realization → exists_nonzero_smooth_multiplier → affine_model_ideal_condition → affine_model_height_bound_of_coeff_control → lang_silverman_bound_1

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
