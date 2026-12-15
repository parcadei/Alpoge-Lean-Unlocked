import P.SubmoduleLimitModel_M50531
import P.DifferentialHeightData_M91580

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1
open Matrix Complex
open W hiding has_valuation_pullback_bounds matrix_extension_hypothesis hypersurface_valuation_condition even_theta_size_condition coordinate_field_generation polynomial_method_hypothesis AffineLieMorphism differential_integrality_condition_2 parametric_polynomial_prime_condition even_theta_independence valuation_frame_condition_3 valuation_extension_assumption even_theta_relations_compatible differential_valuation_condition_3 valuation_differentiability_condition differential_valuation_bound local_derivation_condition_3 signed_level_compact_cover_criterion
open analytic_on_complex_ball (has_normalized_inverse_data local_parameter differential_height_family_condition sum_100 exists_bounded_integer_kernel_generators)
open Metric Filter Topology

def projective_line_zero_count {n : ℕ} (v : complex_coordinate_condition n ℤ) : complex_coordinate_condition n ℝ := cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero v)
def power_series_evaluation_valuation_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (B : ℕ) (R : Set (complex_coordinate_condition n ℤ)), (∀ r ∈ R, ∀ i, |r i| ≤ B) → ∃ v : Fin n → complex_coordinate_condition n ℤ,
  (∀ j, (∀ i, |v j i| ≤ (B + 2) ^ c) ∧ ∀ r ∈ R, r ⬝ᵥ v j = 0) ∧ (∀ x : complex_coordinate_condition n ℝ, (∀ r ∈ R, projective_line_zero_count r ⬝ᵥ x = 0) →
    x ∈ Submodule.span ℝ (Set.range fun j => projective_line_zero_count (v j))) ∧ ∀ K : transform_compatible n ℤ, (∀ i j, |K i j| ≤ B) → Kᵀ = K →
    (∀ x, (∀ r ∈ R, r ⬝ᵥ x = 0) → (∀ j, x ⬝ᵥ K *ᵥ v j = 0) → x = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (B + 2) ^ c ∧
      ∀ a : complex_coordinate_condition n ℤ, ∃ b, (∀ r ∈ R, r ⬝ᵥ b = 0) ∧ ∀ j, (N • a - b) ⬝ᵥ K *ᵥ v j = 0
def bounded_relation_of_valuation_cover : Prop := homogeneous_point_criterion_1 fun c D => ∀ x ∈ D.X, ∀ v, c * deriv_div_sub_of_eigenvectors D x v ≤ 1 → ∃ x' ∈ D.X, deriv_div_sub_of_eigenvectors D x x' ≤ c * deriv_div_sub_of_eigenvectors D x v ∧
  (∀ y ∈ D.X, ad D.L ℝ v *ᵥ y = 0 ↔ y = x') ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x' *ᵥ w = 0
def analytic_differential_condition_89 : Prop := finite_fiber_closure → adjoint_differential_measure_condition → power_series_evaluation_valuation_condition → bounded_relation_of_valuation_cover → differential_valuation_condition_5
def valuation_extension_of_local : Prop := finite_fiber_closure → adjoint_differential_measure_condition → intermediate_field_valuation_extension_property

def short_relation_gap_approximation : Prop := ∀ (ι : Type) [Fintype ι], ∃ c₀ : ℕ, ∀ C : ℕ, ∃ e : Fin c₀ → ℕ, ∀ (τ : ℝ) (l : ι → ℝ), 0 < τ →
  ∃ (s : Fin c₀) (a : ι → ℤ) (φ : ι → ℝ), 0 < e s ∧ (∀ i, |l i - φ i| ≤ e s * τ) ∧ ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
    (∑ i, m i * a i = 0 → ∑ i, m i * φ i = 0) ∧ (0 < ∑ i, m i * a i → C * e s * τ ≤ ∑ i, m i * φ i)
def CompatibleLieCongruences {n : ℕ} (P : matrix_transformation_group n) (a : Fin n → ℤ) (b : ℤ) : RootCorootAxioms n := Submodule.span ℚ ((fun i => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (P.1ᵀ i)) '' {i | b ≤ a i})
structure Adj_101 (D : IsHypersurfacePresentation) (T C : ℕ) (y y₁ h : complex_coordinate_condition D.n ℝ) : Prop where
  pt : 2 ≤ T ∧ WronskianValuationBounds D T y₁ ∧ h ∈ D.pp y₁ ∧ y = NormedSpace.exp (ad D.L ℝ h) *ᵥ y₁
  adjoint_sub_eq_smul_imaginary_unit : ∃ (P : matrix_transformation_group D.n) (a : Fin D.n → ℤ) (ψ : ℤ → ℝ), N.Mri_100 D (CompatibleLieCongruences P a) ∧ (∀ i, quadratic_forms_eq_sum_embeddings D y₁ (projective_line_zero_count (P.1ᵀ i)) ≤ T ∧
    ad D.L ℝ h *ᵥ projective_line_zero_count (P.1ᵀ i) - ψ (a i) • projective_line_zero_count (P.1ᵀ i) ∈ derivation_residue_set (CompatibleLieCongruences P a (a i + 1))) ∧ ψ 0 = 0 ∧
    ∀ b ∈ insert 0 (Set.range a), ∀ c ∈ insert 0 (Set.range a), c < b → C * Real.log T ≤ ψ b - ψ c
def analytic_derivative_condition_22 : Prop := ∀ n, ∃ c₀ : ℕ, ∀ C : ℕ, valuation_derivation_principle fun c D X => D.n ≤ n → ∃ 𝒯 : Finset ℕ, 𝒯.card ≤ c₀ ∧ ∀ y ∈ D.X, ∃ T ∈ 𝒯,
  X + 2 ≤ T ∧ T ≤ (X + 2) ^ c ∧ ∃ y₁ h, Adj_101 D T C y y₁ h
def analytic_derivative_bound_2 : Prop := finite_fiber_closure → short_relation_gap_approximation → analytic_derivative_condition_22
def adjoint_approximation_fixed_point_transfer : Prop := homogeneous_point_criterion_1 fun c D => ∀ T C y y₁ h t, c ≤ C → Adj_101 D T C y y₁ h → differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over t) → rational_matrix_bound_2 T t → aeval_eq_zero_iff_of_prime_relation t y = y → aeval_eq_zero_iff_of_prime_relation t h = h
def analytic_differential_hypothesis_5 : Prop := homogeneous_point_criterion_1 fun c D => ∀ T C y y₁ h s τ κ, 0 < C → Adj_101 D T C y y₁ h → Lie.OrthogonalTripotentDecomposition D.L y₁ h (s := s) τ κ →
  (∀ j, C * Real.log T ≤ τ j) ∧ (∀ μ : ℝ, ∃ S : Set (complex_coordinate_condition D.n ℤ), (∀ v ∈ S, quadratic_forms_eq_sum_embeddings D y₁ (projective_line_zero_count v) ≤ T ^ c) ∧
    ⨆ ν ≥ μ, Module.End.eigenspace (ad D.L ℝ (∑ j, κ j)).mulVecLin ν = Submodule.span ℝ (projective_line_zero_count '' S)) ∧
  (∃ b : D.CompactDomainData, analytic_on_complex_ball.AdjointSpectrumConditions b y₁ (∑ j, κ j) ∧ ∀ j, quadratic_forms_eq_sum_embeddings D y₁ (projective_line_zero_count (b.N j)) ≤ T ^ c) ∧ ∀ t, 0 < s → differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over t) → t * t = 1 → rational_matrix_bound_2 T t →
    aeval_eq_zero_iff_of_prime_relation t y₁ = y₁ → aeval_eq_zero_iff_of_prime_relation t h = h → ∃ (a : D.CompactDomainData) (j : Fin a.m), aeval_eq_zero_iff_of_prime_relation t (projective_line_zero_count (a.N j)) = projective_line_zero_count (a.N j) ∧ T ^ C * quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (a.N j)) ≤ T ^ c
def analytic_differential_condition_42 : Prop := finite_fiber_closure → power_series_evaluation_valuation_condition → analytic_differential_hypothesis_5
def analytic_differential_condition_14 : Prop := analytic_derivative_condition_22 → adjoint_approximation_fixed_point_transfer → analytic_differential_hypothesis_5 → root_coroot_span
def continuous_field_embedding_condition : Prop := finite_fiber_closure → differential_measure_condition → analytic_derivative_condition_22 → padic_complex_absolute_value_condition
def wronskian_bounded_approximation : Prop := valuation_derivation_principle fun c D X => ∀ B l y, D.OrderedFamilyIso D l → rational_matrix_bound_2 B l → y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) → ∃ y₁ ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
  WronskianValuationBounds D ((X + B + 2) ^ c) y₁ ∧ ∀ Z, WronskianValuationBounds D Z y → deriv_div_sub_of_eigenvectors D y₁ y ≤ (X + B + Z + 2) ^ c
def analytic_condition_of_derivative_continuity : Prop := finite_fiber_closure → analytic_derivative_condition_22 → adjoint_approximation_fixed_point_transfer → wronskian_bounded_approximation

def periodic_half_plane_decay : Prop := ∀ (F : ℂ → ℂ) (s p M : ℝ), 0 < s → 0 < p → DifferentiableOn ℂ F {z | -2 * s < z.im} →
  (∀ z, -2 * s < z.im → F (z + p) = F z) → (∀ z : ℂ, z.im = -s → ‖F z‖ ≤ M) → Tendsto F (comap im atTop) (𝓝 0) →
    ‖F 0‖ ≤ M * Real.exp (-(2 * Real.pi * s / p))
def power_series_local_valuation_condition : Prop := homogeneous_point_criterion_1 fun c D => ∀ (a : D.CompactDomainData) (j : Fin a.m) (s : ℝ), ∀ y ∈ D.X, 0 < s → c * s ^ 2 * quadratic_forms_eq_sum_embeddings D y (projective_line_zero_count (a.N j)) ≤ 1 →
  ∃ (β : ℂ → complex_coordinate_condition D.n ℝ) (p : ℝ → ℝ), Tendsto p atTop atTop ∧ 1 / 2 ≤ p (-s) ∧
    (∀ f, D.DifferentiablePointGerm f → DifferentiableOn ℂ (fun z => f (β z)) {z | -2 * s < z.im}) ∧ ∀ z : ℂ, -2 * s < z.im →
      D.PeriodUniformization (a.complex_linear_combination_1 (Pi.single j z)) y (β z) ∧ sum_100 D (β z) * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 (Pi.single j z))) y‖ ^ 2 = p z.im * sum_100 D y
def analytic_extension_property_4 : Prop := zilber_pink_height_conjecture → finite_fiber_closure → scale_dominance_valuation_extension → power_series_local_valuation_condition
def differential_growth_condition_1 : Prop := monomial_parameter_count_condition → analytic_derivative_condition_22 → adjoint_approximation_fixed_point_transfer → analytic_differential_hypothesis_5 → periodic_half_plane_decay → power_series_local_valuation_condition → polynomial_method_hypothesis

def tripotent_decomposition_of_adjoint_approximation : Prop := homogeneous_point_criterion_1 fun c D => ∀ T y y₁ h M, Adj_101 D T c y y₁ h → 3 ∣ M → T ^ c ≤ M → ∃ E, D.OrthogonalTripotentDecomposition M c E ∧
  1 ≤ isi_100 D c E y * √(lie_representation_of_adjoint_generation D y y₁ ^ c) ∧ ∀ Z x, WronskianValuationBounds D Z x → isi_100 D c E x ≤ (T + Z) ^ c ^ 2
def analytic_coordinate_condition_9 : Prop := ∀ (D : IsHypersurfacePresentation) y h s τ κ (m : ℕ) (W : Submodule ℝ ((Fin m → Fin D.n) → ℝ)) (χ : ℝ), y ∈ D.X →
  Lie.OrthogonalTripotentDecomposition D.L y h (s := s) τ κ → (∀ w ∈ W, analytic_on_complex_ball.G.tensor_action (Fin m) (ad D.L ℝ h) *ᵥ w = χ • w ∧ ∀ (ν : ℝ) x, 0 ≤ ν →
    ad D.L ℝ (∑ j, κ j) *ᵥ x = ν • x → analytic_on_complex_ball.G.tensor_action (Fin m) (ad D.L ℝ x) *ᵥ w ∈ W) → ∃ V ≥ W,
    (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ v ∈ V, analytic_on_complex_ball.G.lie_representation_of_adjoint_generation (Fin m) (bifiltration_and_deriv_compatibility_of_over (pairing_condition_of_abs_det_le γ)) *ᵥ v ∈ V) ∧ ∀ v ∈ V, v ⬝ᵥ analytic_on_complex_ball.G.lie_representation_of_adjoint_generation (Fin m) (D.exists_exponential_summability y) *ᵥ v ≤
      Real.exp (2 * χ) * (v ⬝ᵥ analytic_on_complex_ball.G.lie_representation_of_adjoint_generation (Fin m) (D.exists_exponential_summability (NormedSpace.exp (ad D.L ℝ h) *ᵥ y)) *ᵥ v)
def analytic_derivative_bound_11 : Prop := prime_power_residue_ring → ideal_factorization_condition_1 → analytic_coordinate_condition_9
def analytic_differential_extension : Prop := zilber_pink_height_conjecture → finite_fiber_closure → differential_measure_condition → power_series_evaluation_valuation_condition → analytic_differential_hypothesis_5 → analytic_coordinate_condition_9 → tripotent_decomposition_of_adjoint_approximation
def graded_vanishing_filtration_bound_2 : Prop := ∀ (D : IsHypersurfacePresentation) (T M k : ℕ) f, 0 < M → D.OrthogonalTripotentDecomposition M k f → ∃ C : ℝ, ∀ y y₁ h, Adj_101 D T 1 y y₁ h →
  isi_100 D k f y * √(lie_representation_of_adjoint_generation D y y₁ ^ k) ≤ C
def norm_power_le_sum_of_linear_products : Prop := ∀ (r : ℕ) (G : Type) [Fintype G] (A : G → transform_compatible r ℂ), (∀ g, (A g).det ≠ 0) → ∃ (s : Finset (complex_coordinate_condition r ℂ)) (C : ℝ),
  ∀ x : complex_coordinate_condition r ℂ, ‖x‖ ^ Fintype.card G ≤ C * ∑ b ∈ s, ‖∏ g, b ⬝ᵥ A g *ᵥ x‖
def analytic_differential_relation : Prop := finite_fiber_closure → analytic_derivative_condition_22 → tripotent_decomposition_of_adjoint_approximation → graded_vanishing_filtration_bound_2 → norm_power_le_sum_of_linear_products → linear_relations_analytic_matrix_condition

def GradedFractionGenerators {e : ℕ} (Ω : Set (Fin e → ℂ)) (a : ℕ) (f : (Fin e → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ ∃ C : ℝ, ∀ z ∈ Ω, ‖f z‖ * infDist z Ωᶜ ^ a ≤ C
def coordinate_decomposition_on_convex_domain : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a f, IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω → 0 ∈ Ω → 0 < a → GradedFractionGenerators Ω a f →
  ∃ g : Fin e → _, (∀ j, GradedFractionGenerators Ω a (g j)) ∧ ∀ z ∈ Ω, f z = f 0 + ∑ j, z j * g j z
def graded_generator_separating_origin : Prop := ∀ e (Ω : Set (Fin e → ℂ)) a m μ (l : Fin m → (Fin e → ℂ) → ℂ), IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
  0 ∈ Ω → 0 < a → (∀ i, GradedFractionGenerators Ω a (l i)) → (∀ j, ∃ b : Fin m → (Fin e → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
    ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z) → ∃ G, GradedFractionGenerators Ω (m * a) G ∧ G 0 ≠ 0 ∧ ∀ z ∈ Ω, z ≠ 0 → (∀ i, l i z = 0) → G z = 0
def derivative_bound_of_analytic_derivative : Prop := coordinate_decomposition_on_convex_domain → graded_generator_separating_origin
def analytic_field_condition : Prop := homogeneous_point_criterion_1 fun c D => (∀ M k f, 0 < M → D.OrthogonalTripotentDecomposition M k f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ (c * k)) ∧
  ∀ β, AnalyticParametrization D β → ∃ C : ℝ, ∀ y ∈ D.X, ∀ z : Fin (differential_anticommutes_with_action D) → ℂ, D.co D.y₀ y = ∑ i, z i • β i → 0 < differential_anticommutes_with_action D →
    let d := infDist z {w | ∑ i, w i • β i ∉ D.co D.y₀ '' D.X}
    (1 + ‖y‖) * d ≤ C ∧ 1 ≤ C * (1 + ‖y‖) * d
def differentiable_germ_decomposition_criterion : Prop := homogeneous_point_criterion_1 fun c D => ∀ M a k h (C : ℝ), 0 < M → 3 ∣ M → D.DifferentiablePointGerm h → (∀ y ∈ D.X, ‖h y‖ ≤ C * (1 + ‖y‖) ^ a) →
  c * (a + 1) ≤ k → D.OrthogonalTripotentDecomposition M k (RationalBoxApproximation.exists_etale_chart_auxiliary D (D.norm_kronecker_eq_mul M) k h) ∧ has_normalized_inverse_data D k (RationalBoxApproximation.exists_etale_chart_auxiliary D (D.norm_kronecker_eq_mul M) k h) ∧ ∀ y ∈ D.X, ∀ v, D.pm D.y₀ *ᵥ v = v →
    HasSum (fun γ : D.norm_kronecker_eq_mul M => deriv_eval_eq_sum_linear_coeff_mul_deriv D v (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ.1 k h) y) (deriv_eval_eq_sum_linear_coeff_mul_deriv D v (RationalBoxApproximation.exists_etale_chart_auxiliary D (D.norm_kronecker_eq_mul M) k h) y)
def analytic_differential_system : Prop := zilber_pink_height_conjecture → finite_fiber_closure → differential_growth_condition → differentiable_germ_decomposition_criterion
def analytic_differential_rank : Prop := absolute_value_hypothesis → graded_generator_separating_origin → analytic_field_condition → differentiable_germ_decomposition_criterion → dedekind_ideal_property

def differential_estimate_property : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData) (j : Fin a.m), valuative_differential_condition D → ContainsSpecialLinear_1 D → ∀ φ : transform_compatible D.n ℚ →ₗ[ℚ] ℚ, φ 1 < 0 → ∀ m : ℚ,
  ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ ε ∈ matrix_sequence_congruence D, φ ε < m ∧ ∀ ω ∈ matrix_sequence_congruence D, pairing_condition_of_abs_det_le γ *ᵥ ω *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) = (ε * ω) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)
def analytic_differential_basis : Prop := growth_subalgebra.witt_coordinate_lift_condition → measure_differentiability_condition → differential_estimate_property
def analytic_germ_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData) (j : Fin a.m) k φ (m : ℕ), valuative_differential_condition D → ContainsSpecialLinear_1 D → D.DifferentiablePointGerm φ → RationalBoxApproximation.AdicLiftingConditions D (D.norm_kronecker_eq_mul 3) k φ →
  let c := fun (r : ℤ) x => ∫ t in (0 : ℝ)..1, SiegelGeometry.ex (-(r * t)) * φ (NormedSpace.exp (ad D.L ℝ ((6 * t) • projective_line_zero_count (a.N j))) *ᵥ x) /
    ad_intertwine_mul_vec D (NormedSpace.exp (ad D.L ℝ ((6 * t) • projective_line_zero_count (a.N j)))) x ^ k
  (∀ r < -(m : ℤ), ∀ x ∈ D.X, c r x = 0) → ∀ r < 0, ∀ x ∈ D.X, c r x = 0
def analytic_differential_span : Prop := monomial_parameter_count_condition → measure_differentiability_condition → differential_estimate_property → analytic_germ_condition_5
def analytic_differential_independence_1 : Prop := analytic_germ_condition_5 → valuation_regularity_condition
def polynomial_extension_criterion : Prop := ∀ D₀ D ι D' ι' N X N' X', valuative_differential_condition D₀ → valuative_differential_condition D → valuative_differential_condition D' → bounded_presentation_embedding D₀ D ι N X → bounded_presentation_embedding D₀ D' ι' N' X' → D.n = D'.n →
  ∃ g, theta_relation_ideal_1 D D' g ∧ g * exists_positive_trace_ratio ι = exists_positive_trace_ratio ι' ∧ ∀ ω ∈ matrix_sequence_congruence D, ∃ ω' ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D'), g * bifiltration_and_deriv_compatibility_of_over ω = ω' * g
def orbit_analytic_derivative_condition : Prop := ∀ D₀, valuative_differential_condition D₀ → ∀ n, ∃ c : ℕ, ∀ D ι X k j (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
  (∀ i, D.OrthogonalTripotentDecomposition 3 k (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ^ 2 ≤ (X + 2) ^ c * (k + 1) ^ (2 * differential_anticommutes_with_action D + 1)
def analytic_differential_compatibility_1 : Prop := monomial_parameter_count_condition → zilber_pink_height_conjecture → prime_power_residue_ring → finite_fiber_closure → scale_dominance_valuation_extension → polynomial_extension_criterion → wronskian_bounded_approximation → polynomial_method_hypothesis → polynomial_witness_bound → ArithmeticAnalyticParametrization → intermediate_field_valuation_extension_property → orbit_analytic_derivative_condition
def eventually_subset_of_iterate_locus_closure : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), 0 < M → 3 ∣ M → 0 < w → (∀ i, D.OrthogonalTripotentDecomposition M w (z · i)) →
  (∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) → Dense {A : Matrix (Fin (differential_anticommutes_with_action D + 1)) (Fin r) ℂ |
    compatible_level_coordinates D.X (fun x => A *ᵥ z x) ∧ ∀ Γ Y k f, Sig_100 D Γ Y → FilteredRationalSection D Γ 1 (w * k) f → Int D.X Set.univ k f fun x => A *ᵥ z x}
def analytic_differential_reduction : Prop := absolute_value_hypothesis → linear_relations_analytic_matrix_condition → eventually_subset_of_iterate_locus_closure → dedekind_ideal_property → orbit_analytic_derivative_condition → E.integral_differential_tensor_lattice → continuous_differential_condition_4
def minor_vanishing_differential_condition : Prop := ∀ (D : IsHypersurfacePresentation) M w r (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) β J, 0 < M → 3 ∣ M → (∀ i, D.OrthogonalTripotentDecomposition M w (z · i)) → AnalyticParametrization D β →
  D.OrthogonalTripotentDecomposition M (w * (differential_anticommutes_with_action D + 1) + 1) (exists_auxiliary_polynomial_degree_bound D β fun x => z x ∘ J) ∧ has_normalized_inverse_data D (w * (differential_anticommutes_with_action D + 1) + 1) (exists_auxiliary_polynomial_degree_bound D β fun x => z x ∘ J) ∧
    ∀ C : ℝ, 0 < w → (∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k) → ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul M) K, C ≤ ‖z y‖ * √(sum_100 D y ^ w)
def analytic_differential_criterion_4 : Prop := linear_relations_analytic_matrix_condition → eventually_subset_of_iterate_locus_closure → dedekind_ideal_property → valuation_regularity_condition → continuous_differential_condition_4 → minor_vanishing_differential_condition → valuation_extension_assumption

end finite_scale_index.polynomial_differentiation_condition_1
