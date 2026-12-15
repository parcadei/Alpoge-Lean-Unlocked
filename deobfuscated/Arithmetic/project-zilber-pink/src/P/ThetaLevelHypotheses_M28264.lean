import P.ArithmeticCompatibility_M13139

set_option autoImplicit false
namespace AlgebraicPolynomials
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation SiegelGeometry.F
def core_condition_9 (k : ℕ) : Prop := uniform_representation_condition k fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, lie_subspace_compatible l x →
  matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧ dim (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) = dyadic_quadratic_valuation_bound l x
structure ThetaLevelHypotheses (k : ℕ) : Prop where
  (lb : ArithmeticCompatibility k) (mod : arithmetic_degree_compatibility k) (period_lattice_transform : arithmetic_height_compatibility k) (cl : period_subspace_preimage_closed k) (polynomial_bound_of_embedding_weights : infinite_place_polynomial_bound_1 k) (alg : arithmetic_polynomial_degree_condition_2 k) (uniform_matrix_estimate_of_arithmetic : core_condition_9 k) (eq_of_bottom_sequence : infinite_place_bound_condition_2 k) (as : indexed_infinite_place_condition_1 k)
  (jump_1 : arithmetic_degree_bound_at_level k) (h_arg_13969 : indexed_regular_condition k) (algebraic_condition_of_theta : ∀ S, even_theta_bound k S) (spec : ∀ S, even_theta_relations_hold k S) (analytic_estimate_of_local_identity : infinite_place_condition k) (homogeneous_pullback_vanishing : archimedean_polynomial_condition k) (finite_set_condition_of_polynomial : arithmetic_height_bound_at_level k) (mem_of_iterate_smul_relation : infinite_place_coefficient_bound k)
structure NondegenerateThetaFrame (k : ℕ) : Prop extends ThetaLevelHypotheses k where
  (rel : theta_uniformity k) (polynomial_bound_of_height_data : lie_relation_dimension_compatibility k)
def differential_coordinate_value (k : ℕ) (S : DerivationEmbeddingInvariance) : Prop := ∀ g, differentiable_function_integral_estimate.arithmetic_index_condition k g fun M => ∀ a : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S a)
theorem prime_power_modulus_comparison {k g M : ℕ} (l : differentiable_function_integral_estimate.Ari_100 k g M) : 3 ∣ M :=
  l.dvd_of_eval_norm_le (by norm_num) (PolynomialMatrix_4.exists_alg_hom_of_relations k (by omega))
end AlgebraicPolynomials
