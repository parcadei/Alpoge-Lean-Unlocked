import P.WeightedIrreducibilityBounds_M71291
import P.ArithmeticAction_M89826
import P.ExistsBoundedAnnihilatorOfAeval_M17741

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.admissible_weight
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.integral_matrix_polynomial_bound
open SiegelGeometry.weighted_degree_sequence_condition (preserves_tagged_data)

def number_field_valuation_hypothesis_1 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def analytic_differential_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.BoundedPolynomialData D q (𝒜 i) ∧ H.BoundedPolynomialData D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ δ ∈ D.norm_kronecker_eq_mul 3, 𝒜 i * inv_height_bound_iff_mul_mem γ = inv_height_bound_iff_mul_mem δ * 𝒜 i) ∧ ∀ α, H.BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i
def continuous_measure_condition : Prop := bounded_product_principle fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.SplitInvariantFrame V A → ∀ g ∈ m.Γ, ∀ x, m.ConjugatePeriodLattice V A (g • x) x → g ∈ A) ∧
  (m.Ari_100 A → ∀ x x', m.ConjugatePeriodLattice V m.Γ x x' → ∃ g ∈ m.Γ, m.ConjugatePeriodLattice V A (g • x) x')
def valuative_polynomial_condition : Prop := bounded_product_principle fun _ m V p => ∀ A, m.Ari_100 A → ¬ p ∣ A.relIndex m.Γ → m.SplitInvariantFrame V A
def binary_polynomial_valuation_condition : Prop := bounded_product_principle fun T m V _ => ∀ A σ Φ c, m.Ari_100 A → m.SplitInvariantFrame V A → T.compatible_automorphisms σ Φ → preserves_tagged_data V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.WittCoordinateLift V c → m.cartier_image_condition Alg_100 c → T.orbit_approximation σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.ValuationIntegralityCriterion V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.WittCoordinateLift V x → V.valuation (T.ev x (Φ f - f)) < 1
def witt_lift_transfer_and_valuation_maxima : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p (g : T.G), PairedRepresentationBounds m V p → (∀ x, m.cartier_image_condition Alg_100 x → m.WittCoordinateLift V x → ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x)) →
  (∀ x, m.WittCoordinateLift V x → ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x)) ∧ ∀ w, m.ValuationIntegralityCriterion V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def valuation_condition_1 : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V p (g : T.G) A A', T.measure_compatibility → PairedRepresentationBounds m V p → PairedRepresentationBounds m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.SplitInvariantFrame V A →
  m'.SplitInvariantFrame V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.WittCoordinateLift V (s • x)) ↔ ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x)) → m.OrderedFamilyIso V m' g
def local_coordinate_bound_of_large_subset : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization), (∀ g, eventual_valuation_property fun _ V => m.OrderedFamilyIso V m' g) ∧ ∀ x, m.cartier_image_condition Alg_100 x → eventual_valuation_property fun _ V => m.WittCoordinateLift V x
def theta_stabilizer_action_norm_bound : Prop := ∀ (T : CompatibleLevelOperators) (_ : T.PadicComplexRealization) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.ideal_tuple_condition j f →
  (∀ i, T.ideal_tuple_condition j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    eventual_valuation_property fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def Sig_100 (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.norm_kronecker_eq_mul N, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α
def field_range_le_of_ratios_generate (x : T.X) : complex_coordinate_condition D'.n ℝ := trdeg_of_independent_coordinate_polynomials α (o.pr x)
end
def uniform_certificate_property (P : ∀ (T : CompatibleLevelOperators) (D D' : IsHypersurfacePresentation) (_ : ProjectiveRealization T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.LevelIndexedCoordinateFamily), T.PadicComplexRealization → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, WeightedPullbackData D D' d α) → Is o α C 3 m → P T D D' o α C m
def NaturalScalarFamilyCondition {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def polynomial_valuation_principle_2 : Prop := uniform_certificate_property fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, field_range_le_of_ratios_generate o α x = y ∧ (NaturalScalarFamilyCondition C y → m.cartier_image_condition Alg_100 x)) ∧ (∀ x, field_range_le_of_ratios_generate o α x ∈ D'.X ∧
    (m.cartier_image_condition Alg_100 x → NaturalScalarFamilyCondition C (field_range_le_of_ratios_generate o α x)) ∧ (∀ x', field_range_le_of_ratios_generate o α x = field_range_le_of_ratios_generate o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : PadicComplexValuation p), (∃ s : ℂˣ, m.WittCoordinateLift v.V (s • x)) ↔ admissible_real_coordinates v C (field_range_le_of_ratios_generate o α x)) ∧
  (∀ d δ, WeightedPullbackData D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → field_range_le_of_ratios_generate o α (g • x) = trdeg_of_independent_coordinate_polynomials δ (field_range_le_of_ratios_generate o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, Sig_100 o α N A ∧ m.Ari_100 A ∧ ∀ p, p.Prime → N ∈ filtered_action_condition D'.n p → ¬ p ∣ A.relIndex m.Γ
def polynomial_valuation_bounds : Prop := uniform_certificate_property fun _ _ _ o α C m => ∀ p (v : PadicComplexValuation p) N A, PairedRepresentationBounds m v.V p → 0 < N → 3 ∣ N → Sig_100 o α N A → m.SplitInvariantFrame v.V A →
  ∀ x x', GermExpressionBound v C N 0 (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') ↔ ∃ s s' : ℂˣ, m.ConjugatePeriodLattice v.V A (s • x) (s' • x')
def kernel_vector_polynomial_valuation_condition_1 : Prop := uniform_certificate_property fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.GaloisLevelCompatibility σ y y' u → 0 < N → Sig_100 o α N A →
  m.Ari_100 A → ConjugatePeriodLattice (3 * N) (u (3 * N)) 1 → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.GaloisLevelCompatibility σ (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') v → ConjugatePeriodLattice (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.orbit_approximation σ Φ A x x'
def valuation_subring_extension_condition : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) σ d α y y' u, WeightedPullbackData D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.GaloisLevelCompatibility σ y y' u →
  ConjugatePeriodLattice (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α y') v ∧ ScaledFiltrationCompatibility u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, ConjugatePeriodLattice (Q ^ j) (u (Q ^ j)) 1) → ∀ j, ConjugatePeriodLattice (Q ^ j) (v (Q ^ j)) 1
def continuous_differential_condition : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → ∀ A B : transform_compatible D.n ℚ, (∀ a, fib_100.centralizes_rational_vector D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def PeriodIsogenyData (V : ValuationSubring ℂ) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (Q : ℕ) (s : Finset ℂ) (y : complex_coordinate_condition D.n ℝ) : Prop := NaturalScalarFamilyCondition C y ∧
  ∀ σ, preserves_tagged_data V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.GaloisLevelCompatibility σ y y u ∧ ∀ j, ConjugatePeriodLattice (Q ^ j) (u (Q ^ j)) 1
def valuation_polynomial_bound : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) y p (v : PadicComplexValuation p), D.complex_matrix_function_condition y → p.Prime → ∃ s, ∀ Q ∈ filtered_action_condition D.n p, PeriodIsogenyData v.V C Q s y
def valuation_polynomial_compatibility_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), eventual_valuation_property fun p V => ∀ h y, NaturalScalarFamilyCondition C y → admissible_real_coordinates (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ filtered_action_condition D.n p, PeriodIsogenyData V C Q s y
def Gen_100 {p : ℕ} (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (y : complex_coordinate_condition D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def multivariate_valuation_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ q, 0 < q ∧ eventual_valuation_property fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, Gen_100 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, WeightedPullbackData D D q α ∧ Gen_100 ⟨V, h⟩ C (trdeg_of_independent_coordinate_polynomials α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (admissible_real_coordinates ⟨V, h⟩ C (trdeg_of_independent_coordinate_polynomials α y) → admissible_real_coordinates ⟨V, h⟩ C y)
def multivariate_polynomial_valuation_estimate : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily), ∃ Q, 0 < Q ∧ eventual_valuation_property fun p V => ∀ h s y, PeriodIsogenyData V C Q s y → admissible_real_coordinates (p := p) ⟨V, h⟩ C y
def polynomial_valuation_condition_12 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization), T.measure_compatibility → eventual_valuation_property fun p V => PairedRepresentationBounds m V p
def residue_condition_at_prime : Prop := ∀ (D : IsHypersurfacePresentation), ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ y ∈ D.X, arithmeticAction_1 γ y = y → γ = 1
def valuation_polynomial_bound_of_elimination : Prop := SiegelGeometry.F.complex_automorphism_orbit_laws → F.polynomial_continuity_condition_4 → F.polynomial_elimination_condition_11 → residue_condition_at_prime → polynomial_family_property_1 → continuous_differential_condition → valuation_polynomial_bound
def valuation_polynomial_compatibility_of_bound : Prop := SiegelGeometry.F.complex_automorphism_orbit_laws → F.polynomial_elimination_condition_11 → F.polynomial_continuity_condition_4 → simultaneous_projective_realization → polynomial_valuation_condition_12 → continuous_measure_condition → valuative_polynomial_condition → binary_polynomial_valuation_condition → local_coordinate_bound_of_large_subset → polynomial_valuation_principle_2 → kernel_vector_polynomial_valuation_condition_1 → valuation_polynomial_bound → valuation_polynomial_compatibility_2
def multivariate_valuation_of_matrix_hypotheses : Prop := H.polynomial_condition_over_number_field → analytic_differential_condition_3 → simultaneous_projective_realization → local_coordinate_bound_of_large_subset → theta_stabilizer_action_norm_bound → polynomial_valuation_principle_2 → multivariate_valuation_condition_1
def valuation_polynomial_estimate_of_extension : Prop := SiegelGeometry.F.complex_automorphism_orbit_laws → valuation_subring_extension_condition → multivariate_valuation_condition_1 → multivariate_polynomial_valuation_estimate
def polynomial_valuation_lifting : Prop := SiegelGeometry.F.complex_automorphism_orbit_laws → F.polynomial_continuity_condition_4 → residue_condition_at_prime → simultaneous_projective_realization → polynomial_valuation_condition_12 → continuous_measure_condition → valuative_polynomial_condition → witt_lift_transfer_and_valuation_maxima → valuation_condition_1 → polynomial_valuation_principle_2 → polynomial_valuation_bounds → valuation_subring_extension_condition → valuation_polynomial_bound → valuation_polynomial_compatibility_2 → multivariate_polynomial_valuation_estimate → ∀ S, even_theta_integrality S

end finite_scale_index.admissible_weight
