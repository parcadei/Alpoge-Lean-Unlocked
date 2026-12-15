import P.PrimeConditionOfMeromorphic_M81368
import P.ResidueFinsetOfBaseCondition_M51449
import P.TransferCompFiltration_M71624

namespace ExplicitBounds_1.PrimeConfigurations

theorem prime_condition_of_meromorphic_1 (hV : auxiliary_arithmetic_condition_1) (hW : counting_and_weight_hypotheses) (hR :
    meromorphic_valuation_condition_2.modular_matrix_and_residue_cover_conditions) : residue_configuration_condition :=
  ⟨finite_index_set_bound, finite_metric_estimate, finite_type_finset_bound, finset_bound_of_meromorphic_valuation hR, prime_condition_of_meromorphic hR, finite_set_weight_bound,
    residue_finset_of_base_condition hV, finite_modular_estimate_of_condition hW, modular_estimate_of_continuity hV, finite_configuration_of_continuity hR, continuous_configuration_estimate, continuous_finite_selection,
    finite_type_of_prime_residue hW, continuous_finite_bound⟩

end ExplicitBounds_1.PrimeConfigurations
