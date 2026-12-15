import P.TaggedMatrixFamilyCondition_M70318
import P.NormSqMulPowLeSumOfSquares_M43018
import P.ThetaIntegralityCondition_M68704
import P.PolynomialSubmoduleCriterion_M09907
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
import P.EquivariantCoordinateAlgebra_M96394
import P.DistLeOfRareResidueError_M16618
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteCoordinates
open finite_scale_index NumberFieldPolynomials_5
open finite_scale_index.Top (hypersurface_root_condition)
open SiegelGeometry (power_series_order_ideal)
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (g R : ℕ)

def arithmetic_valuation_witness_predicate := norm_sq_mul_pow_le_sum_of_squares fun h : E.polynomial_bound_in_finrank_and_height S => h D
def joint_index_and_prime_data_bounds : Prop := (∃ c ≤ R, arithmetic_valuation_witness_predicate S D c) ∧ (∃ c ≤ R, finite_prime_data_1 S D c) ∧ (∃ c ≤ R, analytic_number_field_condition_at S D c) ∧ (∃ c ≤ R, finite_prime_family_1 c) ∧
  ∃ c ≤ R, prime_indexed_valuation_specialization (Fin D.n) 3 (2 * D.n ^ 2) 1 c
def finite_index_scale (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.obs_100 ∧ 0 < c => h.1 κ c h.2
structure Adj_101 : Prop where
  io : Fintype.card (power_series_order_ideal g) ≤ R
  norm_kronecker_eq_mul : ∃ M ≤ R, 0 < M ∧ 12 ∣ M ∧ (∃ c 𝒯, SiegelGeometry.Base g M c 𝒯) ∧ SiegelGeometry.level_action_with_cyclotomic_multiplier g M ∧
    ∃ a ≤ R, ∃ b ≤ R, norm_bound_high_imaginary (fun h : SiegelGeometry.witt_height_condition ⊥ M (SiegelGeometry.exi_130 g) => h) a b
  eval_eq_zero_of_mapped_theta_vanishing : ∃ e ≤ R, norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.minimal_prime_count_and_generator_bounds => h g) e
  red : ∃ c₀ c₁ c₂ C : ℝ, norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.valuation_reduction_principle => h g) c₀ ∧ norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.binary_relation_polynomials ∧ 0 < c₀ => h.1 g c₀ h.2) c₁ ∧
    norm_sq_mul_pow_le_sum_of_squares (fun h : SiegelGeometry.coordinate_degree_condition ∧ 0 < c₁ => h.1 (power_series_order_ideal g) c₁ h.2) c₂ ∧ finite_index_scale (power_series_order_ideal g × power_series_order_ideal g) (min c₁ c₂ ^ 2) C ∧ C ≤ R
def analytic_differentiability_condition_2 : Prop := ∀ g R, ContainsSpecialLinear_1 R → g ≤ R → Adj_101 g (A 9 R)

def matrix_domain_data := norm_sq_mul_pow_le_sum_of_squares fun h : Top.even_theta_relation_condition_3 S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def even_theta_relation_condition_3 (F : ℕ → ℕ) : Prop := ∀ D U₀ R, ContainsSpecialLinear_1 R → GeneratedFunctionAlgebra S D U₀ R → joint_index_and_prime_data_bounds S D R → ∃ c ≤ F R, matrix_domain_data S D U₀ c
structure IsQuasiperiodicLift : Prop where
  integral_projection_criterion : SiegelGeometry.F.complex_automorphism_orbit_laws ∧ SiegelGeometry.coefficientNorm_1 ∧ SiegelGeometry.nondegenerate_matrix_conditions ∧ SiegelGeometry.exponential_coordinate_list ∧ SiegelGeometry.lie_trace_nondegeneracy ∧ SiegelGeometry.polynomial_continuity_condition_17 ∧ SiegelGeometry.lie_normalizer_reduction_2 ∧ SiegelGeometry.small_range_lie_subspace_laws ∧ SiegelGeometry.continuous_polynomial_condition_36 ∧ SiegelGeometry.TypeARootRelations ∧ SiegelGeometry.absolute_value_hypothesis ∧ SiegelGeometry.unlikely_intersection_height_bound_2 ∧ SiegelGeometry.elimination_zilber_pink_height_bound ∧
    SiegelGeometry.finite_place_chordal_distance_properties.integral_extension_condition_3 ∧ MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws ∧ MatrixSubmoduleGeometry.constraint_indicator_product
  xs : F.lie_trace_nondegeneracy ∧ F.lie_normalizer_reduction_2 ∧ coefficient_family_field_extension_condition ∧ polynomial_family_property_1 ∧ fib_100.polynomial_analyticity_condition_1 ∧ fib_100.multivariate_polynomial_condition_29 ∧ ClosedProjectiveEmbedding.theta_prime_valuation_condition ∧ BinaryPolynomial_1.prime_valuation_condition S ∧ BinaryPolynomial_1.product_locus_dimension_bound_1 S
  e : integral_polynomial_hypothesis.kernel_generator_valuation_condition ∧ indexed_polynomial_row.intermediate_field_condition_46 ∧ integral_polynomial_hypothesis.number_field_prime_condition ∧ (E.analytic_matrix_condition_17 → integral_polynomial_hypothesis.absolute_value_bound_statement) ∧ integral_polynomial_hypothesis.chart_index_and_discriminant_condition ∧ integral_polynomial_hypothesis.frobenius_intertwining_matrix_criterion ∧ indexed_polynomial_row.polynomial_relation_condition_18 ∧ integral_polynomial_hypothesis.valuation_condition_over_number_fields_1 ∧ integral_polynomial_hypothesis.integer_kernel_valuation_condition ∧ integral_polynomial_hypothesis.number_field_data_nonempty ∧ indexed_polynomial_row.Ext S
def finite_type_condition_3 : Prop := K.power_series_valuation_hypothesis → matrix_norm_mul_pow_sum_bound → analytic_differentiability_condition_2 → ∀ S, IsQuasiperiodicLift S → ∀ F, GradedFractionGenerators F → prime_measure_bound_condition_1.tagged_matrix_uniform_bound F → even_theta_relation_condition_3 S (mem_succ_of_bounded_iteration F)
end PolynomialMethods.FiniteCoordinates
