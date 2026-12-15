import P.IntegerTupleProbability_M81879
import P.FiniteExponentialBound_M68437
import P.MapIntegerCoordinatesEqPi_M54835
import P.IntegerTupleProbability_M40564
import P.MeasureOrLeAdd_M66921

noncomputable section
namespace ExplicitBounds_1

def auxiliary_arithmetic_condition_1 : Prop :=
  residue_density_condition ∧ modular_mass_bound ∧ residue_average_condition_1 ∧
  modular_measure_decay ∧ residue_measure_lower_bound ∧ residue_measure_upper_bound ∧ finite_measure_growth_condition_1 ∧
  measure_family_condition_1 ∧ finite_measure_comparison ∧ modular_measure_regular ∧ residue_measure_approximation ∧
  finite_measure_condition_15 ∧ residue_family_condition_1 ∧ measure_comparison_condition_5 ∧ residue_measure_condition_7 ∧ residue_measure_bound_1 ∧
  modular_measure_invariance ∧ residue_measure_comparison_2 ∧ modular_density_bound ∧ residue_mass_condition ∧ modular_measure_compatibility_1 ∧
  residue_measure_uniformity ∧ residue_measure_concentration ∧ modular_average_bound ∧ residue_measure_additivity ∧ modular_measure_condition_1 ∧ modular_measure_estimate_2 ∧
  modular_distribution_bound ∧ finite_measure_decay_condition ∧ permuted_measure_condition

theorem auxiliary_arithmetic_condition_holds : auxiliary_arithmetic_condition_1 :=
  ⟨finite_type_bound_1, finite_type_estimate_1, finite_measure_estimate_8,
    finite_residue_measure_estimate_2, residue_measure_lower_bound_holds, residue_measure_exp_estimate, finite_measure_exponential_bound,
    finite_measure_criterion_2, finite_measure_index_condition, finite_modular_measure_bound,
    modular_measure_estimate_1, finite_measure_condition_5, finite_family_measure_estimate,
    finite_set_measure_bound_2, residue_measure_exp_bound, finite_residue_measure_bound,
    residue_finset_estimate, residue_measure_formula, finite_residue_type_property, residue_mass_condition_holds,
    finite_residue_principle, residue_measure_criterion, finite_residue_measure_bound_3, residue_family_comparison_symm,
    finite_residue_distribution_bound, finite_residue_measure_estimate, finite_residue_measure_bound_1, residue_measure_family_bound, finite_exponential_bound_3,
    permuted_measure_condition_holds⟩

end ExplicitBounds_1
