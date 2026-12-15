import P.MRingComplexityFiltration_M47911
import P.ExistsIntegralCommutatorExpansion_M21339
import P.ExistsPositiveTraceRatio_M58780
import P.IsIntegralOfPrimeLocalTests_M65323
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball
open Matrix Complex Filter Topology Metric
open SiegelGeometry (HomogeneousEliminationData ex)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility exists_integral_lift_of_integer matrix_analytic_on matrix_directional_derivative has_polynomial_relation_on)

section
variable (D : IsHypersurfacePresentation)
def local_parameter (γ : matrix_transformation_group D.n) : transform_compatible D.n ℂ := γ.1.map (Int.cast : ℤ → ℂ)
def differential_height_family_condition (g : transform_compatible D.n ℝ) : Prop := N.ProductFieldAutomorphism D g ∧ ∀ y ∈ D.X, g *ᵥ y ∈ D.X
def exists_bounded_integer_kernel_generators (x : complex_coordinate_condition D.n ℝ) : transform_compatible D.n ℂ := D.e2 (-star (D.co D.y₀ x))
def sum_100 (y : complex_coordinate_condition D.n ℝ) : ℝ := ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D y) y‖
def has_normalized_inverse_data (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ^ 2 * sum_100 D y ^ k ≤ C
def height_estimate_of_quartic_duplication (γ : matrix_transformation_group D.n) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℂ := f (arithmeticAction_1 γ y) / D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k
def SeparatingPolynomialData (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := ∀ (a : D.CompactDomainData), ∀ x ∈ D.X, ∀ j (y : ℝ → complex_coordinate_condition D.n ℝ),
  (∀ t : ℝ, 0 ≤ t → D.PeriodUniformization (a.complex_linear_combination_1 (Pi.single j (I * t))) x (y t)) →
    Tendsto (fun t : ℝ => f (y t) / D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 (Pi.single j (I * t)))) x ^ k) atTop (𝓝 0)
variable {D}
def wit_100 (a : D.CompactDomainData) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) : Prop := ∃ ε > 0, ∀ x ∈ a.K, ∀ z y,
  (∀ j, 0 ≤ (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → ε * ‖D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x‖ ^ k ≤ ‖f y‖
structure AdjointSpectrumConditions (a : D.CompactDomainData) (x h : complex_coordinate_condition D.n ℝ) : Prop where
  mem : x ∈ D.X ∧ h ∈ D.pp x
  exi_200 : ad D.L ℝ h ^ 3 *ᵥ x = ad D.L ℝ h *ᵥ x
  differential_bound_of_chart_power : ad D.L ℝ h * (ad D.L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad D.L ℝ h ^ 2 - 1) = 0
  top : ∀ v, ad D.L ℝ h *ᵥ v = v ↔ v ∈ Submodule.span ℝ (Set.range fun j => cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)))
end

def smooth_continuity_condition_2 : Prop := ∀ D : IsHypersurfacePresentation,
  (∀ g, N.ProductFieldAutomorphism D g → ∀ x ∈ D.X, ∀ y, N.real_pair_transform_condition D g x y → D.automorphy_factor_pow_ne_zero_and_continuous g x ≠ 0 ∧ (∀ g', D.automorphy_factor_pow_ne_zero_and_continuous (g' * g) x = D.automorphy_factor_pow_ne_zero_and_continuous g' y * D.automorphy_factor_pow_ne_zero_and_continuous g x) ∧
    sum_100 D y * ‖D.automorphy_factor_pow_ne_zero_and_continuous g x‖ ^ 2 = ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x * (g.map star)⁻¹ * g) x‖) ∧
  (∀ g, differential_height_family_condition D g → differential_height_family_condition D g⁻¹ ∧ ∀ y ∈ D.X, N.real_pair_transform_condition D (g.map ofReal) y (g *ᵥ y)) ∧
  (∀ γ, real_matrix_condition D.L D.y₀ γ → differential_height_family_condition D (γ.1.map (Int.cast : ℤ → ℝ))) ∧
  (∀ x ∈ D.X, ∀ y ∈ D.X, x ≠ y → sum_100 D x * sum_100 D y < ‖D.automorphy_factor_pow_ne_zero_and_continuous (exists_bounded_integer_kernel_generators D x) y‖ ^ 2) ∧
  ∃ (C : ℝ) (c : ℕ), (∀ y ∈ D.X, 0 < sum_100 D y ∧ sum_100 D y ≤ 1 ∧ ‖y‖ * sum_100 D y ≤ C ∧ 1 ≤ C * (1 + ‖y‖) ^ c * sum_100 D y ∧
    ‖D.co D.y₀ y‖ ≤ C) ∧ ∀ g, differential_height_family_condition D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖)
def analytic_curve_norm_growth_bound : Prop := ∀ (D : IsHypersurfacePresentation) (β : ℂ → complex_coordinate_condition D.n ℝ), Set.MapsTo β matrix_point_compatibility D.X →
  AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) matrix_point_compatibility → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ matrix_point_compatibility, ‖β u‖ ≤ C * exists_integral_lift_of_integer u ^ c
def period_uniformization_near_ultrafilter_limit : Prop := ∀ (D : IsHypersurfacePresentation) P (c : ℝ) U y₁ (𝒰 : Ultrafilter (complex_coordinate_condition D.n ℝ)), 0 < c → D.lie_subspace_compatible U y₁ →
  (∀ᶠ y in (𝒰 : Filter _), y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∧ D.CompatibleValuationFamily P c y) → ∃ (a b : D.CompactDomainData) (x₀ h : complex_coordinate_condition D.n ℝ), AdjointSpectrumConditions b x₀ h ∧
    (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U ∧ ad D.L ℝ h *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j)) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j))) ∧ a.K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∧ x₀ ∈ a.K ∧
    a.K ∈ 𝓝[D.analytic_sequence_of_auxiliary_hypotheses U y₁] x₀ ∧ ∀ (R : ℝ), ∀ O ∈ 𝓝 x₀, ∀ᶠ y in (𝒰 : Filter _),
      ∃ x ∈ O ∩ a.K, ∃ t : Fin a.m → ℝ, (∀ j, R ≤ t j) ∧ D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x y
def analytic_matrix_condition : Prop := ∀ (D : IsHypersurfacePresentation) (a : D.CompactDomainData) U x₀, D.lie_subspace_compatible U x₀ → (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) → ∃ (k : ℕ) (ξ : Fin k → complex_coordinate_condition D.n ℂ),
  a.m + k = D.dyadic_quadratic_valuation_bound U x₀ ∧ (∀ i, ξ i ∈ D.slice U x₀) ∧ (∀ z x y, x ∈ D.analytic_sequence_of_auxiliary_hypotheses U x₀ → D.PeriodUniformization (a.complex_linear_combination_1 z) x y → y ∈ D.analytic_sequence_of_auxiliary_hypotheses U x₀) ∧
  ∀ O ∈ 𝓝 (0 : (Fin a.m → ℂ) × (Fin k → ℂ)), ∀ᶠ x in 𝓝[D.analytic_sequence_of_auxiliary_hypotheses U x₀] x₀, ∃ p ∈ O,
    N.real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 p.1) * D.e2 (∑ i, p.2 i • ξ i)) x₀ x
def ClosedProjectiveEmbedding : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∃ (g : transform_compatible D.n ℂ), ∃ O ∈ 𝓝[D.X] y₁,
  (∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous g y ≠ 0) ∧ ∀ f ∈ D.affine_pullback_mem, ∃ E : ℕ → complex_coordinate_condition D.n ℝ → ℂ,
    (∀ᶠ k in atTop, D.OrthogonalTripotentDecomposition M k (E k) ∧ has_normalized_inverse_data D k (E k) ∧ ∀ y ∈ D.X,
      HasSum (fun γ : D.norm_kronecker_eq_mul M => f (arithmeticAction_1 γ.1 y) / D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ.1) y ^ k) (E k y)) ∧
    TendstoUniformlyOn (fun k y => E k y * D.automorphy_factor_pow_ne_zero_and_continuous g y ^ k) f atTop O ∧ ∀ y ∈ D.X, (∀ γ ∈ D.norm_kronecker_eq_mul M, arithmeticAction_1 γ y ≠ y₁) →
      Tendsto (fun k => ‖E k y‖ ^ 2 * (sum_100 D y * sum_100 D y₁) ^ k) atTop (𝓝 0)
def eventually_exists_automorphic_matrix : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ), 0 < M → 3 ∣ M → ∀ y₁ ∈ D.X, ∀ᶠ k in atTop, ∃ G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ,
  (∀ i j, (fun y => G y i j) ∈ D.affine_pullback_mem) ∧ (G y₁).det ≠ 0 ∧ ∀ y ∈ D.X, (1 - D.exi_101 y) * G y * D.exi_101 D.y₀ = 0 ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul M, G (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • (local_parameter D γ * G y)
def analytic_matrix_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (ι : Type) (g : ι → transform_compatible D.n ℂ) (f : ι → complex_coordinate_condition D.n ℝ → ℂ) (C : ℝ) (c : ℕ), (∀ i, D.DifferentiablePointGerm (f i)) →
  (∀ y ∈ D.X, (∀ i, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g i) y‖ ∧ ‖f i y‖ ≤ C * ((1 + ‖y‖) * (1 + ‖D.automorphy_factor_pow_ne_zero_and_continuous (g i) y‖)) ^ c) ∧
    ∀ T : ℝ, 1 ≤ T → ∀ s : Finset ι, (∀ i ∈ s, ‖D.automorphy_factor_pow_ne_zero_and_continuous (g i) y‖ ≤ T) → (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c) →
  ∀ k, 2 * c + 2 ≤ k → (fun y => ∑' i, f i y / D.automorphy_factor_pow_ne_zero_and_continuous (g i) y ^ k) ∈ D.affine_pullback_mem ∧ ∀ K ⊆ D.X, IsCompact K → ∀ ε > 0,
    ∃ s : Finset ι, ∀ y ∈ K, (Summable fun i => ‖f i y / D.automorphy_factor_pow_ne_zero_and_continuous (g i) y ^ k‖) ∧
      ∑' i : {i // i ∉ s}, ‖f i y / D.automorphy_factor_pow_ne_zero_and_continuous (g i) y ^ k‖ ≤ ε
def analytic_matrix_criterion_2 : Prop := ∀ (D : IsHypersurfacePresentation) (b : D.CompactDomainData) x₀ h, AdjointSpectrumConditions b x₀ h → ∃ (g : transform_compatible D.n ℂ) (C : ℝ) (c : ℕ),
  (∀ z, D.exi_101 D.y₀ * g * D.e2 (b.complex_linear_combination_1 z) = D.exi_101 D.y₀ * g) ∧ ∀ y ∈ D.X,
    (∀ γ, real_matrix_condition D.L D.y₀ γ → 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖) ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : Finset (D.X → ℂ),
      (∀ φ ∈ s, ∃ γ, real_matrix_condition D.L D.y₀ γ ∧ (φ = fun x => D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) x.1) ∧ ‖D.automorphy_factor_pow_ne_zero_and_continuous (g * local_parameter D γ) y‖ ≤ T) →
        (s.card : ℝ) ≤ C * ((1 + ‖y‖) * T) ^ c
def linear_relations_analytic_matrix_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) P (c : ℝ) U y₁, 0 < M → 0 < c → D.lie_subspace_compatible U y₁ → ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧
  (∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, D.CompatibleValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y₁ ∧ (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ wit_100 a k f
def analytic_matrix_hypothesis : Prop := ∀ D : IsHypersurfacePresentation, (∃ 𝓜 : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ), ∀ f, f ∈ 𝓜 ↔ f ∈ D.affine_pullback_mem) ∧ (∀ g, D.automorphy_factor_pow_ne_zero_and_continuous g ∈ D.affine_pullback_mem) ∧
  ∀ γ k f, real_matrix_condition D.L D.y₀ γ → (f ∈ D.affine_pullback_mem → height_estimate_of_quartic_duplication D γ k f ∈ D.affine_pullback_mem) ∧ (∀ M, D.OrthogonalTripotentDecomposition M k f → D.OrthogonalTripotentDecomposition M k (height_estimate_of_quartic_duplication D γ k f)) ∧
    (has_normalized_inverse_data D k f → has_normalized_inverse_data D k (height_estimate_of_quartic_duplication D γ k f))
def finite_family_type : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) (a : D.CompactDomainData) K, 0 < M → IsCompact K → K ⊆ D.X → ∃ η > 0, ∃ O, IsOpen O ∧
  D.co D.y₀ '' K ⊆ O ∧ (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z, (∀ j, -η < (z j).im) → ∃ y, D.PeriodUniformization (a.complex_linear_combination_1 z) x y) ∧
  ∀ k f, D.OrthogonalTripotentDecomposition M k f → ∃ Θ : (Fin a.m → ℂ) × complex_coordinate_condition D.n ℂ → ℂ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
    (∀ x ∈ D.X, D.co D.y₀ x ∈ O → ∀ z y, (∀ j, -η < (z j).im) → D.PeriodUniformization (a.complex_linear_combination_1 z) x y →
      Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) * D.automorphy_factor_pow_ne_zero_and_continuous (D.e2 (a.complex_linear_combination_1 z)) x ^ k = f y) ∧
    (SeparatingPolynomialData D k f → ∀ p ∈ ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0)
def algebraic_specialization_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) k f, 0 < k → has_normalized_inverse_data D k f → SeparatingPolynomialData D k f

end finite_scale_index.analytic_on_complex_ball
