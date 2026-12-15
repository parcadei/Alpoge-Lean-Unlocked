import P.ExistsUniformIntegralSpanBound_M83926
import P.AuxiliaryPolynomialBounds_M62117
import P.SquareCornerBounds_M00159

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialGrowth
open finite_scale_index Matrix
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 number_field_evaluation_estimate congruent_at_prime complex_of_rooted_direction_system)
open PolynomialMatrix_4 (E Num_100)
open PolynomialMethods.B (exists_uniform_period_matrix_reduction ComplexPeriodPresentation)
open finite_scale_index.polynomial_differentiation_condition_1 (IterateGrowthBounds eval_ratio_field_descent)
open Module (finrank)
def relation_witness_compatible {g : ℕ} (τ : WittCoordinateLift g) (N : ℕ) : Prop := τ ∈ exi_130 g ∧ ∃ U : Set (upper_half_plane_relation g ℤ), (∀ A ∈ U, (∀ A' ∈ U, A * A' = A' * A) ∧
  complex_of_rooted_direction_system τ * A.map Int.cast = A.map Int.cast * complex_of_rooted_direction_system τ ∧ eval_ratio_field_descent A ≤ N) ∧ complex_of_rooted_direction_system τ ∈ Submodule.span ℝ ((fun A => A.map Int.cast) '' U)
def intermediate_matrix_condition : Prop := ∀ g M, 0 < M → PolynomialMatrix_4.norm_kronecker_eq_mul g ∣ M → Num_100 g M (E 90 M) ∧ PolynomialMatrix_4.theta_frame_condition_2 g M (E 90 M)
def bounded_degree_field_for_theta_frame : Prop := ∀ g M b, Num_100 g M b → PolynomialMatrix_4.theta_frame_condition_2 g M b → ∃ c ≤ A 30 b, ∀ (τ : WittCoordinateLift g) N, relation_witness_compatible τ N →
  ∃ k, SiegelGeometry.finite_place_chordal_distance_properties.GeneratedFunctionAlgebra M k τ ∧ finrank ℚ k ≤ (N + 2) ^ c ∧ SiegelGeometry.finite_place_chordal_distance_properties.arithmetic_point_condition M k τ ((N + 2) ^ c)
def intermediate_field_matrix_condition_5 : Prop := ∀ R (k : IntermediateField ℚ ℂ) z, ContainsSpecialLinear_1 R → FiniteDimensional ℚ k → finrank ℚ k ≤ R → z ∈ k → W.BoundedAlgebraicInteger R z → is_dependent_over_set (A 3 R) z
def norm_le_const_mul_norm_pow : Prop := ∀ g M 𝒯, SiegelGeometry.Sig_100 g M 𝒯 → ∀ (D : IsHypersurfacePresentation) r τ B q p b 𝒥, W.valuative_differential_condition D → IterateGrowthBounds (g := g) D 1 r τ B q → polynomial_differentiation_condition_1.EvenAutomorphicFunctionConditions D 1 τ p b 𝒥 →
  ∀ Γ Y k f, polynomial_differentiation_condition_1.Sig_100 D Γ Y → polynomial_differentiation_condition_1.FilteredRationalSection D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖polynomial_differentiation_condition_1.valuation_bound_weighted_family D τ M b 𝒥 y‖ ^ k
def intermediate_field_matrix_condition_1 : Prop := B.local_section_map_property fun D g _ c R => exists_uniform_period_matrix_reduction g R → ∀ τ, B.AffineLieMorphism c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ M, 0 < M → 3 ∣ M → ∀ δ : SiegelGeometry.GermExpressionBound g,
  congruent_at_prime (N * M) δ.1 1 → ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelGeometry.arithmeticAction_1 δ.1 (τ x) → ∃ γ ∈ D.norm_kronecker_eq_mul M, ComplexPeriodPresentation τ γ δ
def prime_field_principle : Prop := B.local_section_map_property fun D _ _ c R => ∀ τ, B.AffineLieMorphism c τ → ∀ y, AdjointGeneratingTriple.FilteredCoefficientConditions D R y → relation_witness_compatible (τ y) (A 30 R)
def matrix_growth_condition_1 (F : ℕ → ℕ) : Prop := ∀ D R, HeightGrowthBounds D R → W.valuative_differential_condition D → (∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) → AdjointGeneratingTriple.AuxiliaryPolynomialBounds D (F R)
def multivariate_polynomial_relation_13 : Prop := ∀ F, GradedFractionGenerators F → prime_finset_condition_6.matrix_extension_condition_4 F → prime_finset_condition_6.matrix_growth_condition_1 F → matrix_growth_condition_1 (mem_succ_of_bounded_iteration F)
def intermediate_field_matrix_property_1 : Prop := B.algebraic_ratio_approximation → B.exists_bounded_invariant_family_and_order → B.bounded_iterate_growth_witness → B.minimal_prime_count_and_generator_bounds → B.corner_polynomial_specialization_condition → B.square_corner_polynomial_reduction_condition → intermediate_matrix_condition → bounded_degree_field_for_theta_frame → intermediate_field_matrix_condition_5 → norm_le_const_mul_norm_pow → intermediate_field_matrix_condition_1 → prime_field_principle →
  ∀ F, GradedFractionGenerators F → AdjointGeneratingTriple.field_extension_bound_of_auxiliary_polynomials (mem_succ_of_bounded_iteration F)
end PolynomialMethods.PolynomialGrowth
