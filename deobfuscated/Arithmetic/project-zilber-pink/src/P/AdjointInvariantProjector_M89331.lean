import P.ExistsUniformValuationBoundOfIsAlgebra_M77903
import P.WeightedIrreducibilityBounds_M35247
import P.ExistsBoundedAnnihilatorOfAeval_M35780

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates
open Matrix MvPolynomial finite_scale_index finite_scale_index.IsHypersurfacePresentation adjoint_mem_and_neg_eigenvalue Filter

def stable_under_bounded_equations {s r : ℕ} (ζ : V s) (b : ℕ) (S : Set (V r)) : Prop :=
  ∀ p ∈ S, ∀ p', (∀ Q, complex_polynomial_condition_2 ζ b Q → (eval p Q = 0 ↔ eval p' Q = 0)) → p' ∈ S
def cone_coordinate_coefficient {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) {r : ℕ} (θ : complex_coordinate_condition D.n ℝ → V r) (k : ℕ) (y : complex_coordinate_condition D.n ℝ) (J : Fin (c.N + 1) → Fin r) : ℂ :=
  fib_100.exists_auxiliary_polynomial_degree_bound c (fun i x => θ x (J i)) y ^ k
def AdjointInvariantProjector (D : IsHypersurfacePresentation) (e Ψ : transform_compatible D.n ℂ) : Prop := e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * D.complex_structure_intertwine D.y₀ = 0 ∧
  Ψ * ((scaled_mul_mem_filtration D.L ℂ)⁻¹ * (Matrix.of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.exi_101 D.y₀)) = 1
structure GeneratedFunctionAlgebra {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (K : analytic_matrix_data.ScaledLaurentMonomialData D) (M : ℕ) {s : ℕ} (ζ : V s) (b : ℕ) : Prop where
  sz : ContainsSpecialLinear_1 b ∧ projective_point_field_condition D.L b ∧ Ari_100 M b ∧ C.r 3 ≤ b ∧ C.r M ≤ b ∧ BoundedAnalyticChart D K b
  wr : ∃ k ≤ b, RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k ∧ ∃ (t : ℂ) (Q : _ → MvPolynomial _ ℂ), 1 ≤ b * ‖t‖ ∧ ∀ J,
    (Q J).IsHomogeneous (k * (K.N + 1) + 1) ∧ complex_polynomial_condition_2 ζ b (Q J) ∧ ∀ y ∈ D.X, cone_coordinate_coefficient K.toHomogeneousConePresentation (C.θ 3) k y J = t * eval (C.θ 3 y) (Q J)
  ar : multivariate_polynomial_condition_29.analytic_projection_condition b C ∧ multivariate_polynomial_condition_29.differential_estimate_condition b C
  co : ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ t, Adj_101 b t ∧ t⁻¹ * γ ∈ D.norm_kronecker_eq_mul M
  transfer_invariant_valuation_predicate : stable_under_bounded_equations ζ b {p | ∃ u u', joint_value_condition D.X (C.θ 3) (C.θ M) (u, u') ∧ p = Fin.append u u'}

def analytic_derivative_condition_23 : Prop := ∀ D : IsHypersurfacePresentation, ∀ y ∈ D.X, ∀ y₁ ∈ D.X, ∀ e, exi_107 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ 65536 * exi_107 D y (D.pm y *ᵥ e)
def exists_locus_preserving_involution : Prop := ∀ D, ∃ e Ψ, AdjointInvariantProjector D e Ψ
def graded_system_of_generated_function_algebra : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) K M s (ζ : V s) b b', GeneratedFunctionAlgebra C K M ζ b → A 3 b ≤ b' → GradedAnalyticSystem D M (C.θ M) ζ b'
def uniform_complex_parameter_and_scaling : Prop := ∀ R, ContainsSpecialLinear_1 R → ∃ (ζ : ℂ) (N : ℕ), is_dependent_over_set (A 1 R) ζ ∧ 0 < N ∧ N ≤ A 2 R ∧
  (∀ r (P : MvPolynomial (Fin r) ℂ), ZeroFreePolydisc R P → complex_polynomial_condition_2 ![ζ] (A 2 R) ((N : ℂ) • P)) ∧ ∀ r (S : Set (V r)), bounded_automorphy_condition R (· ∈ S) → stable_under_bounded_equations ![ζ] (A 3 R) S
def one_le_mul_norm_of_eval_identity : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (c : holds_after_finite_extension.HomogeneousConePresentation D) R b k (t : ℂ) (Q : _ → MvPolynomial _ ℂ), ContainsSpecialLinear_1 R → R ≤ b → C.r 3 ≤ b → k ≤ b →
  ‖D.y₀‖ ≤ R → dependent_automorphy_entries ℂ R c.B → ‖C.θ 3 D.y₀‖ = 1 → multivariate_polynomial_condition_29.analytic_jacobian_condition R b C → multivariate_polynomial_condition_29.valuation_witness_exp_lower_bound b C →
  (∀ J, ZeroFreePolydisc b (Q J) ∧ cone_coordinate_coefficient c (C.θ 3) k D.y₀ J = t * eval (C.θ 3 D.y₀) (Q J)) → 1 ≤ A 6 b * ‖t‖
def polynomial_growth_condition_35 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M, 0 < M → 3 ∣ M → ∃ K s ζ b, GeneratedFunctionAlgebra C K M (s := s) ζ b

variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
def tagged_matrix_family_condition (P : ∀ D : IsHypersurfacePresentation, D.LevelIndexedCoordinateFamily → ℕ → ℕ → Prop) : Prop := ∀ D M R, HeightGrowthBounds D R → Ari_100 M R → P D (S.C D) M R
def adjoint_projector_polynomial_family_condition : Prop := ∀ D R, HeightGrowthBounds D R → AdjointGeneratingTriple.FilteredSectionBounds F D R ∧ AdjointGeneratingTriple.BaseChangeCompatibility F D (AdjointGeneratingTriple.ProjectiveThetaUniformization D) R
def prime_field_principle : Prop := tagged_matrix_family_condition S fun D C M R => AdjointGeneratingTriple.Val F D R (C.θ M)
def coordinate_field_condition_of_cone_coeffs : Prop := tagged_matrix_family_condition S fun D C M R => ∀ (c : holds_after_finite_extension.HomogeneousConePresentation D), ∀ k ≤ R, analytic_matrix_data.AnalyticParametrization M k (C.θ M) →
  AdjointGeneratingTriple.complex_coordinate_families_condition D (is_dependent_over_set (F R)) (k * (c.N + 1) + 1) (C.θ M) (cone_coordinate_coefficient c (C.θ M) k)
def differential_integrality_property : Prop := tagged_matrix_family_condition S fun _ C M R => ∃ K ζ, is_dependent_over_set (F R) ζ ∧ ∃ b ≤ F R, GeneratedFunctionAlgebra C K M ![ζ] b
def prime_field_principle_of_valuation : Prop := GradedFractionGenerators F → ExplicitInequalities_1 F S → prime_field_principle (mem_succ_of_bounded_iteration F) S
def polynomial_specialization_condition_97 : Prop := GradedFractionGenerators F → ExplicitInequalities_1 F S → AdjointGeneratingTriple.analytic_regularity_3 F → adjoint_projector_polynomial_family_condition F → prime_field_principle F S → coordinate_field_condition_of_cone_coeffs (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) S
def polynomial_differentiability_condition_2 : Prop := analytic_derivative_condition_23 → exists_locus_preserving_involution → GradedFractionGenerators F → multivariate_polynomial_condition_29.local_valuation_condition_5 F → multivariate_polynomial_condition_29.differential_continuity_condition_36 F → nat_function_growth_condition_3 (mem_succ_of_bounded_iteration F)
def paired_differential_integrality : Prop := uniform_complex_parameter_and_scaling → one_le_mul_norm_of_eval_identity → GradedFractionGenerators F → ExplicitInequalities_1 F S → coordinate_field_condition_of_cone_coeffs F S → nat_function_growth_condition_3 F → valuation_reduction_principle F → multivariate_polynomial_condition_29.nilpotent_period_map_det_norm_criterion F S → multivariate_polynomial_condition_29.signed_level_action_growth_bounds F S → multivariate_polynomial_condition_29.polynomial_boundedness F S → multivariate_polynomial_condition_29.galois_integral_coordinate F S → differential_integrality_property (mem_succ_of_bounded_iteration F) S
def multivariate_polynomial_hypothesis_8 : Prop := adjoint_mem_and_neg_eigenvalue.polynomial_filtration_condition_2 → analytic_polynomial_bound_condition → graded_system_of_generated_function_algebra → FixedFieldGeneratorBounds F → (∀ D, UnitRatioConditions (S.C D)) → nat_function_growth_condition_3 F → differential_integrality_property F S → valuation_reduction_principle F → bounded_rational_parameter_existence (mem_succ_of_bounded_iteration F)
def intermediate_field_matrix_condition_of_bounds : Prop := adjoint_mem_and_neg_eigenvalue.polynomial_filtration_condition_2 → exists_graded_generator_bounds → graded_system_of_generated_function_algebra → global_valuation_condition_6 → polynomial_growth_condition_35 → PolynomialMethods.F.intermediate_field_matrix_condition_19 → finite_scale_index.unlikely_intersection_height_bound → eventual_bounded_theta_family

end PolynomialMethods.AnalyticCoordinates
