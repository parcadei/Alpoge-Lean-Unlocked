import P.BoundedAdjointLattice_M93939
import P.ConfigurationTranslationFiltrationAndB_M94647
import P.UniformizationUpdateAddMul_M34718
import P.FiniteLogEstimate_M70770
import P.IsUnitIntCastOfNotDvd_M56624
import P.PlaceQuadraticEstimate_M75062
import P.ExistsDiscriminantLogBound_M02979

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds_1.FiniteWeights_6

open Ari_102 Ari_102.number_field_zeta_condition MetricCone ExplicitBounds_1.meromorphic_valuation_condition_2

def nonnegative_weight_condition_1 : Prop :=
  prime_residue_bound_15 ∧ finite_residue_condition_8 ∧ matrix_measure_condition_4 ∧ matrix_measure_bound_4 ∧ finite_family_condition_33 ∧
    finite_index_condition_15 ∧ residue_class_condition_8 ∧ prime_matrix_condition_15 ∧ finite_counting_condition_2

theorem nonnegative_real_bound_5 : nonnegative_weight_condition_1 :=
  ⟨prime_residue_estimate_12, finite_log_estimate_2, finite_measure_exponential_bound_1, matrix_measure_bound_holds, configuration_translation_filtration_and_bound,
    finite_index_estimate_8, finite_residue_index_condition, prime_matrix_condition_29, finite_index_criterion_12⟩

def real_weight_bound : Prop :=
  finite_weight_condition

theorem nonnegative_real_comparison : real_weight_bound :=
  finite_weight_estimate_1

end ExplicitBounds_1.FiniteWeights_6
