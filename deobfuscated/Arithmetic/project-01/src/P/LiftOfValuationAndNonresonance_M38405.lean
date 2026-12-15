module
public import P.EventuallyScaleEstimateOfLiftAndShadow_M74015

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Neron_1

def core_condition_alpha : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change
def admissibility_comparison_condition : Prop := intermediate_valuation_restriction
def core_condition_beta : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → product_evaluation_congr
def core_condition_gamma : Prop := is_valuation_extension
def valuation_restriction_condition_66 : Prop := is_valuation_extension → subfield_valuation_compatibility
def analytic_derivative_bound_condition : Prop := local_section_derivative_bound
def structural_hypothesis_4 : Prop := weighted_extension_compatibility
def base_compatibility_condition : Prop := valuation_unit_denominator
def core_condition_delta : Prop := bounded_rational_representation_1
def presentation_hypothesis : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → valuation_unit_denominator → bounded_rational_representation_1 → lifted_basis_of_integral_valuation_presentation
def admissibility_base_condition : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → integral_presentation_of_lifted_basis
def core_condition_epsilon : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → integral_dual_tangent_family_criterion
def core_condition_zeta : Prop := is_valuation_extension → weighted_extension_compatibility → dual_tangent_integrality
def valuation_extension_of_tangent_integrality : Prop :=
  intermediate_valuation_restriction → weighted_extension_compatibility → valuation_unit_denominator → lifted_basis_of_integral_valuation_presentation → integral_presentation_of_lifted_basis → integral_dual_tangent_family_criterion → dual_tangent_integrality → weighted_valuation_extension_condition_1
def admissibility_core_condition : Prop :=
  intermediate_valuation_restriction → is_valuation_extension → local_section_derivative_bound → weighted_extension_compatibility → valuation_unit_denominator → bounded_rational_representation_1 → lifted_basis_of_integral_valuation_presentation → subfield_valuation_restriction_condition
def core_condition_eta : Prop := weighted_extension_compatibility → CommonMeasureFamily
def extension_compatibility_condition_2 : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → power_nonresonance
def finite_realization_condition : Prop := intermediate_valuation_restriction → weighted_extension_compatibility → is_valuation_preserving
def lift_of_valuation_and_nonresonance : Prop :=
  intermediate_valuation_restriction → gram_sum_zero_base_change → is_valuation_extension → weighted_extension_compatibility → bounded_rational_representation_1 → lifted_basis_of_integral_valuation_presentation → weighted_valuation_extension_condition_1 → subfield_valuation_restriction_condition →
  CommonMeasureFamily → power_nonresonance → is_valuation_preserving → Lift
def core_valuation_condition_1 : Prop := subfield_valuation_compatibility → local_section_derivative_bound → valuation_unit_denominator → bounded_rational_representation_1 → intermediate_field_valuation_condition_16
def core_hypothesis_12 : Prop := Lift → weighted_local_height_le_base_change
def core_condition_theta : Prop := weighted_extension_compatibility → weighted_valuation_extension_condition_1 → Lift → intermediate_field_valuation_condition_16 → extension_product_bound
def extension_hypothesis_3 : Prop := intermediate_valuation_restriction → weighted_valuation_extension
def auxiliary_hypothesis_15 : Prop := intermediate_valuation_restriction → product_evaluation_congr → integral_presentation_of_lifted_basis → weighted_valuation_extension_condition_1 → weighted_valuation_extension → weighted_intermediate_valuation_condition_1
def core_condition_iota : Prop := gram_sum_zero_base_change → ValuedSubspaceAxioms
def finite_group_duality_condition : Prop := section_frame_dedekind_field_condition
def admissibility_structural_hypothesis : Prop := section_frame_local_dedekind_condition
def core_condition_kappa : Prop := unique_common_extension
def auxiliary_hypothesis_9 : Prop := section_frame_local_dedekind_condition → unique_common_extension → fixed_field_compositum_condition
def core_condition_lambda : Prop := unique_common_extension → equivariant_embedding_condition
def comparison_hypothesis_10 : Prop := unique_common_extension → fixed_field_compositum_condition → equivariant_embedding_condition → independent_embeddings_twist_condition
def admissibility_comparison_hypothesis : Prop := ValuedSubspaceAxioms → weighted_local_height_le_base_change → extension_product_bound → section_frame_dedekind_field_condition → section_frame_local_dedekind_condition → independent_embeddings_twist_condition → dedekind_arithmetic_condition
def core_condition_mu : Prop := additive_lattice_condition
def core_condition_nu : Prop := intermediate_valuation_restriction → additive_lattice_condition → dual_tangent_base_change
def core_condition_xi : Prop := number_field_point_condition
def fundamental_bound_condition : Prop := additive_lattice_condition → number_field_point_condition → archimedean_height_product_formula
def core_condition_omicron : Prop := additive_lattice_condition → integral_subgroup_condition
def polynomial_continuity_of_product_eval_congr : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → product_evaluation_congr → padic_subfield_polynomial_continuity
def arithmetic_height_condition_2 : Prop := is_valuation_extension → extends_number_field_embedding
def finite_descent_condition : Prop := proper_flat_model_field_range_extension
def admissibility_core_property : Prop := intermediate_valuation_restriction → subfield_valuation_compatibility → weighted_extension_compatibility → integral_subgroup_condition → proper_flat_model_field_range_extension → valuation_realizes_local_ring
def admissibility_core_hypothesis : Prop := integral_subgroup_condition → extends_number_field_embedding → proper_flat_model_field_range_extension → dedekind_localization_condition
def arithmetic_finiteness_condition_1 : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → extends_number_field_embedding → valuation_realizes_local_ring → ideal_factorization_condition_7
def local_arithmetic_condition_5 : Prop := intermediate_valuation_restriction → dedekind_domain_ideal_condition
def arithmetic_hypothesis_6 : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → weighted_valuation_extension_condition_1 → dedekind_localization_condition → valuation_power_bound_1
def ideal_valuation_condition_9 : Prop := number_ring_extension_condition
def core_condition_pi : Prop := extends_number_field_embedding → dedekind_domain_ideal_condition → valuation_power_bound_1 → number_ring_extension_condition → fractional_ideal_norm_bound
def admissibility_hypothesis : Prop := extends_number_field_embedding → proper_flat_model_field_range_extension → additive_lattice_condition → integral_subgroup_condition → ideal_factorization_condition_7 → fractional_ideal_norm_bound → operator_matrix_transport_and_adjoint
def core_condition_rho : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → additive_lattice_condition → extends_number_field_embedding → proper_flat_model_field_range_extension → has_class_group_bound
def finite_family_condition_9 : Prop := fractional_ideal_condition_7
def core_condition_sigma : Prop := number_field_fractional_ideal_condition
def core_condition_tau : Prop := translated_frame_preservation
def core_condition_upsilon : Prop := number_field_fractional_ideal_condition → derivation_rank_realization
def submodule_condition : Prop := number_field_fractional_ideal_condition → DifferentialCoordinateSystem
def admissibility_core_hypothesis_1 : Prop := fractional_ideal_condition_7 → number_field_fractional_ideal_condition → DifferentialCoordinateSystem → ded_100
def global_height_hypothesis : Prop := fractional_ideal_condition_7 → number_field_fractional_ideal_condition → translated_frame_preservation → DifferentialCoordinateSystem → ded_100 → exists_shift_equiv_preserving_series_sum
def comparison_hypothesis_8 : Prop := theta_translation_law
def core_condition_phi : Prop := number_field_fractional_ideal_condition → DifferentialCoordinateSystem → ded_100 → exists_shift_equiv_preserving_series_sum → theta_translation_law → ideal_norm_bound_3
def core_condition_chi : Prop := fractional_ideal_condition_7 → number_field_fractional_ideal_condition → translated_frame_preservation → DifferentialCoordinateSystem → ded_100 → theta_structure_condition
def core_condition_psi : Prop := fractional_ideal_condition_7 → number_field_fractional_ideal_condition → translated_frame_preservation → DifferentialCoordinateSystem → ded_100 → nsmul_surjective_and_card_ker_1
def generic_point_condition : Prop := section_frame_local_dedekind_condition → number_field_fractional_ideal_condition → ded_100 → theta_fixed_field_criterion
def core_condition_omega : Prop := number_field_fractional_ideal_condition → theta_lattice_bounds
def level_condition : Prop := embedding_stabilizer_condition
def auxiliary_condition : Prop := fractional_ideal_condition_3
def core_arithmetic_condition_1 : Prop :=
  fractional_ideal_condition_7 → number_field_fractional_ideal_condition → translated_frame_preservation → DifferentialCoordinateSystem → ded_100 → theta_fixed_field_criterion → embedding_stabilizer_condition → fractional_ideal_condition_3 →
  dedekind_ideal_condition_25
def admissibility_bound_condition : Prop := fractional_ideal_condition_7 → number_field_fractional_ideal_condition → translated_frame_preservation → DifferentialCoordinateSystem → ded_100 → theta_fixed_field_criterion → exceptional_polynomial_height_bound
def descent_hypothesis : Prop := number_field_fractional_ideal_condition → fractional_ideal_condition_3 → ideal_norm_bound
def arithmetic_reduction_hypothesis : Prop :=
  intermediate_valuation_restriction → gram_sum_zero_base_change → additive_lattice_condition → integral_subgroup_condition → extends_number_field_embedding → ideal_norm_bound → number_field_differential_condition_17 → integral_model_hypothesis →
  dedekind_extension_condition_68 → volume_form_eq_sum_top_forms → exists_evaluation_coordinate_integral_ratios → uniform_multiple_field_point_existence
def core_condition_aleph : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → additive_lattice_condition → dual_tangent_base_change → padic_subfield_polynomial_continuity → field_point_condition_map
def core_condition_beth : Prop := intermediate_valuation_restriction → gram_sum_zero_base_change → additive_lattice_condition → integral_subgroup_condition → extends_number_field_embedding → proper_flat_model_field_range_extension → regular_model_uniqueness
def derivation_iterate_bound_of_ideal_conditions : Prop :=
  weighted_intermediate_valuation_condition_1 → section_frame_dedekind_field_condition → section_frame_local_dedekind_condition → dedekind_arithmetic_condition → dual_tangent_base_change → number_field_point_condition → archimedean_height_product_formula → padic_subfield_polynomial_continuity →
  derivation_rank_realization → ideal_norm_bound_3 → theta_structure_condition → nsmul_surjective_and_card_ker_1 → theta_lattice_bounds → dedekind_ideal_condition_25 → exceptional_polynomial_height_bound →
  uniform_multiple_field_point_existence → field_point_condition_map → derivation_iterate_bound
def valuation_representation_condition : Prop := projective_point_field_condition

def core_condition_gimel : Prop := ValuedSubspaceAxioms → additive_lattice_condition → integral_subgroup_condition → extends_number_field_embedding → padic_subfield_polynomial_continuity → operator_matrix_transport_and_adjoint → has_class_group_bound →
  ideal_norm_bound → derivation_iterate_bound → projective_point_field_condition → ∀ (R : ℕ → ℕ → ℕ) (C C₀ C₃ : ℕ → ℕ → ℕ → ℕ) (M₂ : ℕ → ℕ) (C₂ : ℕ → ℕ → ℕ),
    dedekind_uniform_bounds R C → (∀ g n, 0 < R g n ∧ Even (R g n) ∧ M₂ (8 * g) ∣ R g n) →
    (uniform_threshold_bounds M₂ fun g M => C₂ g M) → eventual_model_height_bound_spec C₀ →
    (∀ g n d, C g n d + C₂ (8 * g) (R g n) + 1 ≤ C₃ g n d ∧ C₀ g n d ≤ C₃ g n d) → ternary_arithmetic_bound_condition C₃
def abstract_core_condition : Prop := additive_lattice_condition → regular_model_uniqueness → derivation_iterate_bound → projective_point_field_condition → ∀ R C, dedekind_uniform_bounds R C → height_bound_conjecture
def core_condition_daleth : Prop := ComplexPeriodPresentation → equivariant_family_dedekind_field_condition → ∀ C, ternary_arithmetic_bound_condition C →
  uniform_degree_condition_3 C ∧ uniform_height_bound_condition_1 C

end w_arith.AbelianHeights_1.Dual
