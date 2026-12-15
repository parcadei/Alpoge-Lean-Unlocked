import P.Matrix_Submod_M11701
import P.ExistsKernelVectorOrBoundedMultiplier_M13749
import P.BoundedEmbeddingMul_M39098
import P.ExistsUniformLatticeBound_M51115
import P.IsIntegralOfPrimeLocalTests_M59019
import P.ExistsComplementaryRankMinor_M29385
import P.FgAdjoinAndIsTranscendenceBasis_M74506

set_option autoImplicit false
namespace finite_scale_index.cross_ratios_in_subfield

theorem automorphy_of_valuation_and_polynomial_bounds (em : valuation_extension_assumption) (mul_le_small_rpow : multivariate_integrality_condition) (hu : house_bound_condition) (norm_lt_one_of_trace_bounds : ring_filtration_prime_polynomial_condition) (measure_estimate_of_continuous_graph : analytic_differentiation_principle) (definable_coordinate_bounds : hypersurface_size_condition) (valuation_div_two_le : measure_continuity_condition_5) (derivation_residue_set : analytic_map_differential_bound) (ap : polynomial_coefficient_condition_5) (cl : polynomial_method_condition)
    (v : WeightedAutomorphyFactor.RationalMatrixAlgebraConditions) (first_factor_relation_of_product : polynomial_family_property_1) (fn : galois_level_hom_compatibility) (tendsto_padic_of_pow_dvd_sub : fib_100.polynomial_approximation_condition) (hk : fib_100.siegel_uniformization_of_galois_compatibility) (pc : fib_100.joint_weight_filtration) (ne : Nonempty DerivationEmbeddingInvariance) (complex_of_rooted_direction_system : ∀ S, theta_relations_field_condition S) : torsion_map_lifting :=
  top em mul_le_small_rpow hu norm_lt_one_of_trace_bounds measure_estimate_of_continuous_graph ne fun S => have g := rel_index_bound_and_finite_cover v.lv first_factor_relation_of_product S
    ⟨g, theta_polynomial_criterion definable_coordinate_bounds valuation_div_two_le derivation_residue_set (bounded_embedding_mul v.lv fn tendsto_padic_of_pow_dvd_sub) S g (prime_polynomial_of_degree_bound S (exists_uniform_lattice_bound_1 ap cl S g
      (exists_kernel_vector_or_bounded_multiplier v hk pc (WeightedAutomorphyFactor.PolynomialElimination_1.isi_100 v.lv v.ho v.nu) WeightedAutomorphyFactor.PolynomialElimination_1.finite_index_condition_holds_4 WeightedAutomorphyFactor.PolynomialElimination_1.exists_pullback_graph_subgroup (complex_of_rooted_direction_system S))))⟩

end finite_scale_index.cross_ratios_in_subfield
