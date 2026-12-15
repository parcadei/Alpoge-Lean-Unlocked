import P.ExistsArithmeticEstimateThreshold_M76466
import P.DerivationComparisonOfTranscendenceBas_M70808
import P.ExistsFiniteFiberOffExceptionalSet_M31929
import P.ExistsFiniteFiberOffExceptionalSet_M08422
import P.IsIntegralOfPrimeLocalTests_M59019
import P.PolynomialBoundOfCanonicalHeights_M52317
import P.ExistsComplementaryRankMinor_M29385
import P.InvariantSiegelFamily_M16310
import P.FgAdjoinAndIsTranscendenceBasis_M74506
import P.FinrankAdjoinLeCardOfGaloisLabels_M50339
import P.FiniteIntegerBound_M44333
import P.ClosedSetEqFiniteZeroLocus_M27009

set_option autoImplicit false
namespace finite_scale_index.WeightedAutomorphyFactor

theorem weighted_orbit_add_submonoid (v : RationalMatrixAlgebraConditions) (ch : RationalBoxApproximation.differential_continuity_condition_36) (zp : matrix_differential_hypothesis_1) (complex_of_rooted_direction_system : ∃ S, theta_relations_field_condition S) : integral_extension_absolute_height_bound :=
  all v (ControlledFiberMap.exi_113 v.shifted_commutator_sandwich_eq_zero v.mul_106 v.exists_bounded_integer_kernel_generators) (ArithmeticPlaces.exists_homogeneous_block_restriction v.weighted_projectors_mul_inverse v.a2 v.n1 v.exists_bounded_integer_kernel_generators v.ad_mul_vec_eq_inclusion_mul_ad_mul_projection v.p2 v.projection_eq_of_bracket_eq_zero v.mul_vec_mem) (ArithmeticPlaces.local_orbit_comparison v.n1) (PolynomialElimination_1.isi_100 v.lv v.ho v.nu)
    (PolynomialElimination_1.polynomial_bound_of_canonical_heights v.lv v.fr v.ho) PolynomialElimination_1.exists_pullback_graph_subgroup (PolynomialElimination_1.associated_subspace_eq_span_orbit v.count_le_succ_height_mul_pi v.polynomial_continuity_2 v.lie_normalizer_reduction_1 v.polynomial_matrix_data_5 v.weighted_monomial_mem v.cont_diff_at_smul_fderiv_apply) (ArithmeticPlaces.scalar_tower_polynomial_comparison v (RationalBoxApproximation.analytic_differentiation_property_2 v.lv ch v.ho v.nu))
    (ControlledFiberMap.finrank_adjoin_le_card_of_galois_labels v) (finite_integer_bound v.n1) (PolynomialElimination_1.finite_matrix_count v (PolynomialElimination_1.polynomial_bound_of_canonical_heights v.lv v.fr v.ho)) zp complex_of_rooted_direction_system
theorem finiteness (v : RationalMatrixAlgebraConditions) (ch : RationalBoxApproximation.differential_continuity_condition_36) (zp : matrix_differential_hypothesis_1) (complex_of_rooted_direction_system : ∃ S, theta_relations_field_condition S) : polynomial_degree_condition_1 := fun n L J Γ m a =>
  ⟨complex_of_rooted_direction_system.elim fun _ => polynomial_estimate_of_theta_field (D := ⟨n, L, J, m⟩) v a (PolynomialElimination_1.isi_100 v.lv v.ho v.nu) (PolynomialElimination_1.polynomial_bound_of_canonical_heights v.lv v.fr v.ho) PolynomialElimination_1.finite_index_condition_holds_4,
    exists_arithmetic_estimate_threshold (D := ⟨n, L, J, m⟩) v a (weighted_orbit_add_submonoid v ch zp complex_of_rooted_direction_system n L J Γ m a).2.2.2.1,
    finite_bound_of_arithmetic v zp (field_tower_polynomial_criterion (D := ⟨n, L, J, m⟩) v a)⟩

end finite_scale_index.WeightedAutomorphyFactor
