import P.PrimePowerEvaluation_M69035

namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6

theorem polynomial_measure_of_prime_density (h₁ : prime_degree_bound_of_value_reconstruction) (h₂ : value_reconstruction_of_family_and_measure) (h₃ : prime_measure_of_evaluation_and_specialization) (h₄ : witt_length_comparison_of_prime_density)
    (h₅ : prime_power_evaluation) (h₆ : residue_evaluation_eq_weighted_sup) (h₇ : prime_measure_bound_9) (h₈ : prime_measure_condition_31) (h₉ : prime_measure_condition_18)
    (h₁₀ : prime_measure_bound_4) (h₁₁ : has_prime_density) : prime_power_bound_of_measure_uniformity :=
  fun hC hM hF hB hS => h₁ (h₂ hF (h₃ (h₄ hC hM hF hB h₈ h₉ h₁₀ h₁₁) h₅ h₆ h₇ hS))

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeWeights_6
