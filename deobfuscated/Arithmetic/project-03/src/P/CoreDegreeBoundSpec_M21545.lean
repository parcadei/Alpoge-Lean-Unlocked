import P.Kappa41_M86231
import P.ComputablePolynomialPartPow_M48687
import P.NumberFieldMultivariateCriterion_M55550
import P.FiniteSetHeightConditionHolds_M32918
import P.FieldEstimate_M80540
import P.FiniteFieldFamilyHypothesisHolds_M32891
import P.FiniteFieldFamilyConclusionHolds_M23531
import P.ExistsCommonPolynomialDenominator_M36681

namespace w_arith.Roth_1.Subspace_1

noncomputable abbrev exponential_bound_1 := aggregate_estimate shifted_kappa_bound kappa34_1 (kappa33_1 kappa32_1) (kappa35_1 kappa34_1)
  (fun _ _ d => d) kappa36_1 pairing_degree_bound_2

noncomputable abbrev exponential_parameter := kappa39_1 kappa41_1 kappa34_1 (kappa33_1 kappa32_1)
  (kappa35_1 kappa34_1) kappa36_1

theorem recursive_independence_bound_valid : abc_bound_condition_1 (recursive_independence_bound exponential_bound_1) := recursive_bound_of_independence fueter_polya_independence
theorem independence_estimate : rational_abc_condition_9 := extension_bound_of_independence fueter_polya_independence
theorem independence_bound_computable : rational_abc_height_condition := computable_extension_bound_2 fueter_polya_computable

theorem linear_independence_estimate_1 : abc_height_bound_condition (augmented_matrix_bound_of_shifted_parameters exponential_bound_1) := extension_bound_of_independence_1 fueter_polya_independence
theorem extension_independence_bound : rational_abc_radical_condition := extension_estimate_of_independence fueter_polya_independence
theorem linear_bound_computable : rational_abc_uniform_condition := computable_extension_estimate fueter_polya_computable

theorem polynomial_independence_estimate : abc_radical_bound_condition (successor_index_growth_bound (recursive_independence_bound exponential_bound_1)) := recursive_extension_bound fueter_polya_independence
theorem extension_polynomial_estimate : rational_abc_effective_condition := extension_criterion_of_independence fueter_polya_independence
theorem polynomial_bound_computable : rational_abc_exponent_condition := computable_extension_criterion fueter_polya_computable

theorem explicit_finite_set_extension_bound : abc_inequality_bound (finite_family_degree_bound (kappa40_1 exponential_parameter)) :=
  uniform_extension_bound fueter_polya_classification finite_set_height_condition_holds field_estimate
theorem intermediate_field_exponential_bound : rational_abc_inequality_1 :=
  abc_extension_estimate fueter_polya_classification finite_set_height_condition_holds field_estimate
theorem abc_inequality_rationals_2 : abc_inequality_rat :=
  abc_rat_of_field_estimates packing_bound_computable finite_set_height_condition_holds field_estimate

theorem explicit_log_extension_bound : abc_length_bound_spec (augmented_coordinate_pair_bound (kappa40_1 exponential_parameter)) :=
  intermediate_bound_of_interpolation fueter_polya_classification finite_field_family_hypothesis_holds
    finite_field_family_conclusion_holds
theorem intermediate_field_estimate_1 : exists_abc_length_bound :=
  abc_extension_log_estimate fueter_polya_classification finite_field_family_hypothesis_holds
    finite_field_family_conclusion_holds
theorem abc_inequality_rationals : abc_inequality_rationals_1 :=
  abc_rationals_of_log_estimates packing_bound_computable finite_field_family_hypothesis_holds
    finite_field_family_conclusion_holds

theorem exponential_binomial_bound_1 (n t : ℕ) (hn : 2 ≤ n) :
    Corollaries_1.primitive_zero_sum_radical_bound_1 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (kappa40_1 exponential_parameter n 1 t)) :=
  exponential_binomial_bound fueter_polya_classification finite_field_family_hypothesis_holds
    finite_field_family_conclusion_holds n t hn

theorem abc_bound_extension_degree_budget_1 : abc_bound_condition_2 (extension_degree_budget (kappa40_1 exponential_parameter) degree_complexity_bound) :=
  abc_bound_of_linear_independence_bound fueter_polya_classification
theorem exponential_extension_estimate : rational_abc_coprime_condition := tower_bound_of_linear_independence fueter_polya_classification
theorem exponential_bound_computable : effective_abc_condition := computable_tower_bound packing_bound_computable

theorem logarithmic_extension_bound_2 : abc_bound_condition_3 (height_bound_from_ternary_function (kappa40_1 exponential_parameter)) :=
  log_bound_of_linear_independence_bound fueter_polya_classification
theorem logarithmic_extension_estimate : rational_abc_bound_condition := tower_estimate_of_linear_independence fueter_polya_classification
theorem logarithmic_bound_computable : exists_computable_abc_bound := computable_tower_estimate packing_bound_computable

theorem core_degree_bound_spec_1 : uniform_polynomial_bound_condition_3 core_degree_bound := core_degree_bound_spec
theorem intermediate_field_comparison : rational_abc_conjecture := fun n d => ⟨_, core_degree_bound_spec n d⟩
theorem computable_exponential_bound : rational_abc_condition_2 :=
  ⟨fun p => core_degree_bound p.1 p.2,
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
        Computable.snd)).of_eq fun p => by simp only [core_degree_bound]; ring,
    core_degree_bound_spec⟩

theorem number_field_estimate_3 : torus_fourier_zero_set_lattice_condition := number_field_multivariate_criterion_1 intermediate_field_exponential_bound

theorem exponential_finite_set_bound : polynomial_bound_spec_3 (finite_family_degree_bound (kappa40_1 exponential_parameter)) :=
  binary_parameter_polynomial_condition _ explicit_finite_set_extension_bound

theorem prime_matrix_bound_2 : mixed_system_small_solution_bound (linear_system_bound (augmented_coordinate_pair_bound (kappa40_1 exponential_parameter))) :=
  unary_parameter_polynomial_condition _ explicit_log_extension_bound

theorem prime_bound_computable : mixed_linear_solvability_computable := number_field_polynomial_property_10 abc_inequality_rationals

theorem number_field_polynomial_estimate_15 : multivariate_sampling_condition := number_field_polynomial_test_1 intermediate_field_exponential_bound

end w_arith.Roth_1.Subspace_1
