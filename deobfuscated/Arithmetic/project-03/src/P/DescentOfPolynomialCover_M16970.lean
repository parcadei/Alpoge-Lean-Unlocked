import P.HomCongruenceOfTraceNondegenerate_M54382
import P.SuccPowFiveLeMajorant_M99238
import P.MapEvalNestedMvPolynomial_M88505
import P.ComponentPolynomialEvaluation_M74112
import P.ExistsGeometricBoundOfGenerators_M24880
import P.NormalizedGapBasisMono_M76762
import P.MapUnitAssignment_M86314
import P.MajorantIterateMono_M28392
import P.Sized_M66857
import P.MajorantIterateMono_M96632

namespace w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.FiniteIndexData

theorem descent_of_polynomial_cover (exists_bihomogeneous_coordinates : siegel_generator_iteration_bounds) (finrank_span_aeval_le : number_field_polynomial_condition_68) (complex_matrix_reduction_consequences : IntegralMatrixEstimates)
    (h_arg_12016 : nat_growth_condition) (wide : bihomogeneous_number_field_polynomial_condition) (model_lifting_principles_1 : number_field_polynomial_complexity_condition) (bounded_representation_of_valuation_tests : prime_bound_of_siegel_step_1)
    (exists_bounded_rational_representation : bihomogeneous_height_condition) (root : height_condition_of_siegel_generator_step) (trace : polynomial_condition_of_siegel_step_height)
    (submodule_descent : field_condition_of_siegel_step_polynomials) (cover : bihomogeneous_arithmetic_polynomial_condition_1) (effective_form_of_lift : natural_growth_condition_1)
    (curve_equation_bounds : weighted_order_bound.uniform_cardinality_bound DifferentialHypotheses (PrimeSumEstimates.prime_residue_bound_of_binary_bound PrimeSumEstimates.log_count_bound)) (pass : block_size_condition blockSize_1)
    (clear : local_taylor_congruence.mv_polynomial_degree_condition_3) (elim : MultivariatePolynomialCoefficients.IntegralPolynomialTests) (lifts : number_field_polynomial_condition_4)
    (sizes : ArithmeticReduction.etale_chart_absolute_value_condition) (a : ℕ) : StableLiftFamily (hom_congruence_of_trace_nondegenerate a 7) (number_field_polynomial_size_condition_2 a) :=
  effective_coset_estimate ⟨exists_bihomogeneous_coordinates, finrank_span_aeval_le, complex_matrix_reduction_consequences, h_arg_12016, wide, model_lifting_principles_1, bounded_representation_of_valuation_tests, exists_bounded_rational_representation, root, trace, submodule_descent,
    cover, effective_form_of_lift, polynomial_condition_of_siegel_step_1, prime_finite_family_condition, arithmetic_bound_of_dedekind_valuations, arithmetic_polynomial_integrality_holds,
    arithmetic_polynomial_bound_holds_3, arithmetic_polynomial_reduction_1, arithmetic_polynomial_vanishing_holds, integral_matrix_witness_computability, number_field_polynomial_cover⟩
    curve_equation_bounds pass clear elim lifts sizes a

end w_arith.V.CoprimeSumHypotheses
