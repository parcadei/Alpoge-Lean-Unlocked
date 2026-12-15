import P.ExistsBoundedEliminantOfInvariantFamil_M23460
import P.ExistsPositiveTraceRatio_M89270
import P.PadicComplexValuationPartialDeriv_M97688
import P.DeterminantEquationsOfSubmoduleBound_M61730
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PolynomialMethods.FiniteVariableFamily.Sc]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.R
open Matrix Complex finite_scale_index.L
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation power_series_order_ideal exi_130 complex_of_rooted_direction_system derivation_to_triples stacked_period_matrix toR exists_derivation_over_algebraic_extension real_matrix_of_int PlaceSpecialization disjoint_average_norm_dist_bounds coefficient_norm_estimate nondegenerate_matrix_conditions_hold)
open SiegelGeometry.number_field_prime_condition_16 (exists_nonzero_twisted_power_sum)
open W (BoundedAlgebraicInteger bounded_complex_family ThetaLevelHypotheses bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation WronskianValuationBounds valuative_differential_condition rational_matrix_bound_2)
open analytic_on_complex_ball (sum_100 exists_bounded_integer_kernel_generators local_parameter)
open RationalBoxApproximation (projection_inverse_identities)
variable {D : IsHypersurfacePresentation} {g B : ℕ} {q : ℚ} {l : transform_compatible D.n ℚ} {r : Fin D.n → upper_half_plane_relation g ℚ} {τ : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} {x y : complex_coordinate_condition D.n ℝ} {B₀ : DifferentialGeneratingSystem D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : IterateGrowthBounds D l r τ B q) (hB : IntegralDifferentialBasis D.L D.y₀ D.y₀ B₀) {𝒥 : complex_coordinate_condition D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : GeneratedDegreeBound l τ B₀ p b 𝒥 C)
  (hy : y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l))
include hB
include P hy
end
theorem matrix_independence_of_height (k : zilber_pink_height_conjecture) (pow_100 : PolynomialMethods.FiniteVariableFamily.valuation_reduction_principle) (nu : bounded_presentation_pair_estimates) (derivative_transformed_section : measure_family_condition) (mem_span_bounded_kernel_vectors : differential_independence_condition_1) (sp : imaginary_matrix_entry_arithmetic_bounds) (exists_rational_intertwiner_of_weight_vanishing : differential_independence_1) (norm_lt_one_of_trace_bounds : multivariate_relation_hypothesis_1) : is_adjoint_weight_basis.matrix_basis_condition := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, integral_of_derivation_valuation_bounds h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 curve_point_vanishing_of_fiber_hypotheses x hx => ?_⟩
    replace h := iterate_growth_mono h (Nat.le_add_right B (scaled_mul_mem_filtration D.L ℤ).det.natAbs)
    have shifted_commutator_sandwich_eq_zero : |(scaled_mul_mem_filtration D.L ℤ).det| ≤ (B + (scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := analytic_on_complex_ball.P.valuation_comparison_of_linear_forms (D := D)
    obtain ⟨C', P⟩ := exists_generated_degree_bound_1 h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (finite_index_bound_of_trace_bounds exists_rational_intertwiner_of_weight_vanishing norm_lt_one_of_trace_bounds n g q).chosen_determinant_solution_spec D l r τ _ n1 s1 shifted_commutator_sandwich_eq_zero h x hx
    obtain ⟨_, _, _, -, t⟩ := (germ_bound_of_lie_structure_constants pow_100 nu derivative_transformed_section mem_span_bounded_kernel_vectors sp n g q).chosen_determinant_solution_spec D l r τ _ n1 s1 shifted_commutator_sandwich_eq_zero h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact map_sub_sum_zsmul h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ hx⟩
end finite_scale_index.polynomial_differentiation_condition_1.R
