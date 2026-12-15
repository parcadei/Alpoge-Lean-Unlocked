import P.ModularMatrixExponentialBound_M69522
import P.ResidueSpecializationBilinearBound_M13328
import P.UniformizationCoord_M98738
import P.FiniteResidueCriterion_M14673
import P.ResidueFinsetCardBound_M91861
import P.AbsCoordinateLe_M64786
import P.FiniteFamilyBound_M65245
import P.ExistsDiscriminantLogBound_M87778

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.meromorphic_valuation_condition_2

open Ari_102 Ari_102.number_field_zeta_condition MetricCone

def modular_matrix_and_residue_cover_conditions : Prop :=
  modular_matrix_condition_15 ∧ modular_matrix_condition_8 ∧ matrix_residue_bound ∧ finite_prime_specialization_condition ∧ prime_measure_estimate_6 ∧
      prime_measure_uniformity ∧ prime_measure_growth_condition ∧ finite_partition_condition ∧ finite_counting_condition ∧
      prime_cutoff_compatibility_pair ∧
  residue_field_condition_8 ∧ residue_field_finiteness_condition ∧ prime_residue_fiber_condition ∧ modular_family_condition ∧ prime_reduction_condition_5 ∧ prime_residue_map_condition ∧
      prime_residue_image_condition ∧ prime_residue_card_condition ∧ prime_residue_dimension_condition ∧ prime_residue_bound_condition ∧
  residue_subset_condition ∧ prime_cutoff_bound_of_zero_off_range ∧ modular_sum_bound ∧ residue_set_cardinality_bound ∧
      prime_residue_condition_111 ∧ modular_set_condition ∧ finite_field_family_condition_1 ∧ prime_modulus_condition_6 ∧
      modular_partition_condition ∧ prime_residue_extension_condition ∧ residue_family_condition_7 ∧ finite_family_condition_40 ∧ finite_cover_bound

theorem valuation_norm_condition_holds : modular_matrix_and_residue_cover_conditions :=
  ⟨modular_matrix_exponential_bound, residue_matrix_exp_bound, residue_matrix_condition_19, residue_specialization_bilinear_bound, prime_measure_condition_22,
    prime_measure_uniformity_holds, prime_measure_coordinate_bound, finite_family_bound_10, finite_index_bound_13,
    finite_prime_measure_estimate, finite_residue_criterion, finite_residue_field_criterion, prime_residue_fiber_condition_holds, residue_cardinality_estimate, finite_residue_estimate_1,
    finite_residue_comparison, residue_configuration_bound, modular_prime_estimate, finite_residue_dimension_criterion, finite_residue_selection,
    residue_finset_card_bound, residue_index_estimate, residue_exponential_sum_bound, residue_exponential_tail_bound,
    prime_residue_index_bound, residue_coordinate_estimate, finite_index_condition_12, finite_residue_condition_7,
    finite_residue_family_bound, finite_prime_configuration_bound, prime_residue_card_bound, finite_sum_bound, finite_cardinality_bound_5⟩

def nonnegative_weight_condition : Prop :=
  modular_matrix_growth_condition ∧ finite_set_growth_condition

theorem nonnegative_real_estimate_3 : nonnegative_weight_condition :=
  ⟨finite_matrix_estimate_2, finite_index_sum_bound⟩

end ExplicitBounds_1.meromorphic_valuation_condition_2
