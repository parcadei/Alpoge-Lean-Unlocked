import P.BaseBoundOfWitness_M84147
import P.PairedCoreHypotheses_M65686
import P.SymmetricTransformComponents_M76362
import P.PairingBoundOfGeometricDecay_M50220
import P.ExistsMultipleOfEigenvalueMem_M92490
import P.PrimeDegreeBoundsMapCastIntMatrix_M24824
import P.ExistsHomogeneousOfBoundedPolynomial_M90687

set_option autoImplicit false
namespace ArithmeticAlgebra.J
open finite_scale_index Foundations_1
theorem adjoint_triple_polynomial_method (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.polynomial_method_condition :=
  PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition.exists_multiple_of_eigenvalue_mem
theorem adjoint_triple_polynomial_relation (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.polynomial_family_condition_23 :=
  PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition.etale_solution_iff
theorem adjoint_triple_finite_matrix_bound (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.graded_fraction_valuation_criterion :=
  (adjoint_triple_polynomial_relation o) (abs_value_condition_of_paired_core o) (core_polynomial_bound o) (valued_polynomial_of_paired_core_1 o) (core_adjoint_weight_condition o)
theorem adjoint_triple_degree_bound (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.polynomial_generation_condition_6 :=
  PolynomialMethods.AdjointGeneratingTriple.polynomial_map_differential_condition.polynomial_generation_condition_holds
theorem adjoint_triple_coefficient_bound (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.intermediate_valuation_condition_3 :=
  PolynomialMethods.AdjointGeneratingTriple.ContinuousPolynomial_3.intermediate_valuation_condition_holds_2
theorem matrix_condition_of_paired_core (o : PairedCoreHypotheses) : PolynomialMethods.AdjointGeneratingTriple.automorphy_bound_of_section_uniqueness :=
  (adjoint_triple_degree_bound o) (valued_polynomial_of_paired_core_1 o) (adjoint_triple_coefficient_bound o)
theorem theta_generation_of_finite_encoding (o : PairedCoreHypotheses) (S : DerivationEmbeddingInvariance) (n : PolynomialMethods.J.finite_encoding_bound S) : ThetaGenerationHypotheses S :=
  ⟨n.2, CoreConstructions.theta_admissible_of_paired_core (to_core_hypotheses o) S, ana_103 (up PolynomialMethods.J.coeff_eq_zero_of_independent_powers 16 900) (ana_103 (up (PolynomialMethods.J.uniform_bound_of_galois_measure n) 16 900) (ana_103 (up (valuation_differential_generators_1 o) 16 900) (up (theta_field_generators o S n) 16 900))),
    up (admissible_growth_system o) 16 900, up (core_differential_generators o) 16 900, up (differential_integrality_system o S n) 16 900, up (differential_generators_matrix_condition o) 16 900,
    up (differential_generators_analytic_coordinates o) 16 900, up (differential_generators_prime_field o S n) 16 900, up (number_field_matrix_system o S n) 16 900, up (differential_system_of_paired_core o) 16 900,
    up (intermediate_field_system o S n) 16 900, PolynomialMethods.adjoint_mem_and_neg_eigenvalue.box_parametrization_principle.analytic_bound_of_height_hypotheses (to_core_hypotheses o), core_analytic_coordinates o, adjoint_triple_polynomial_method o, adjoint_triple_finite_matrix_bound o, matrix_condition_of_paired_core o,
    core_finite_index o, core_intermediate_matrix o, matrix_growth_of_hypotheses o, integer_growth_of_hypotheses o, reduction_and_atlas_of_hypotheses o⟩
theorem polynomial_and_dedekind_conditions_of_lifting (h : ArithmeticDifferentials.FiniteScaleHypotheses) : genus_bound_core_condition := (PolynomialMethods.exists_explicit_unit_ratio_bounds (fixed_subfield_valuation_of_core ⟨h⟩)).elim fun S n => mid (theta_generation_of_finite_encoding ⟨h⟩ S n)
end ArithmeticAlgebra.J
