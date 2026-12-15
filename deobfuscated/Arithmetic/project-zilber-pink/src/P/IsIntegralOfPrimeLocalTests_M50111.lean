import P.AnalyticLocalSection_M91625
import P.SumPullbackEqOfBilinearFormEq_M47845

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.W
open Matrix Complex Filter Topology
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
variable (D : IsHypersurfacePresentation)

def BoundedCentralizerWitness : Set (transform_compatible D.n ℝ) := connectedComponentIn {g | differential_height_family_condition D g} 1
def isi_100 (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (y : complex_coordinate_condition D.n ℝ) : ℝ := ‖f y‖ * √(sum_100 D y ^ k)
def SubspaceDivisorData (r : ℝ) (x y : complex_coordinate_condition D.n ℝ) : Prop := x ∈ D.X ∧ (x - y) ⬝ᵥ D.exists_exponential_summability y *ᵥ (x - y) ≤ r ^ 2
def ThetaLevelHypotheses (t : transform_compatible D.n ℝ) : Set (complex_coordinate_condition D.n ℝ) := {y ∈ D.X | t *ᵥ y = y}
def rational_matrix_point_condition (r : ℝ) (h t t' : transform_compatible D.n ℝ) : Prop := ∃ u ∈ BoundedCentralizerWitness D, (∀ i j, |(u - 1) i j| ≤ r) ∧ t' * (h * u) = h * u * t
structure CentralizerChartConditions (t : Fin 2 → transform_compatible D.n ℝ) (Ω : Set (complex_coordinate_condition D.n ℝ)) (η r : ℝ) {ι : Type} (s : ι → Fin 2) (l : ι → transform_compatible D.n ℝ)
    (K : ι → ι → Set (complex_coordinate_condition D.n ℝ)) : Prop where
  cls : ∀ a, ∀ y ∈ ThetaLevelHypotheses D (l a), ∃ h ∈ BoundedCentralizerWitness D, h *ᵥ D.y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ BoundedCentralizerWitness D, h *ᵥ D.y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ rational_matrix_point_condition D r h (t i) (l a)
  finite_condition_of_valuation : ∀ h ∈ BoundedCentralizerWitness D, h *ᵥ D.y₀ ∈ Ω → ∀ a b, s a = 0 → s b = 1 → rational_matrix_point_condition D η h (t 0) (l a) → rational_matrix_point_condition D η h (t 1) (l b) →
    ∀ x ∈ ThetaLevelHypotheses D (l a) ∩ ThetaLevelHypotheses D (l b), SubspaceDivisorData D η x (h *ᵥ D.y₀) → ∃ x' ∈ K a b, SubspaceDivisorData D r x' x
  sub : ∀ a b, K a b ⊆ ThetaLevelHypotheses D (l a) ∩ ThetaLevelHypotheses D (l b)
def saturated_subfield_valuation_obstruction : Prop := ∀ (D : IsHypersurfacePresentation) (t : Fin 2 → transform_compatible D.n ℝ) (η : ℝ), (∀ i, differential_height_family_condition D (t i) ∧ t i * t i = 1 ∧ t i *ᵥ D.y₀ = D.y₀) →
  (∀ v ∈ D.pp D.y₀, (∀ i, t i *ᵥ v = -v) → v = 0) → 0 < η → ∃ c : ℕ, ∀ k, c ≤ k → ∀ (Γ : Subgroup (GL (Fin D.n) ℝ)) Ω
    (ι : Type) [MulAction Γ ι] s l K (f : ι → complex_coordinate_condition D.n ℝ → ℂ), CentralizerChartConditions D t Ω η (1 / k) s l K →
    (∀ γ ∈ Γ, γ.1 ∈ BoundedCentralizerWitness D ∧ (∀ y ∈ Ω, γ.1 *ᵥ y ∈ Ω) ∧ ∀ y ∈ D.X, γ.1 *ᵥ y = y → γ = 1) →
    (∀ r, {γ ∈ Γ | SubspaceDivisorData D r (γ.1 *ᵥ D.y₀) D.y₀}.Finite) →
    (∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * γ.1.1 = γ.1.1 * l a ∧
      ∀ y ∈ ThetaLevelHypotheses D (l a), f (γ • a) (γ.1.1 *ᵥ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.1.map ofReal) y ^ k * f a y) →
    (∀ a, D.DifferentiablePointGerm (f a) ∧ ∀ y ∈ ThetaLevelHypotheses D (l a), isi_100 D k (f a) y ≤ 1) → (∀ a b, ∀ y ∈ K a b, f a y = f b y) →
    ∃ u, D.DifferentiablePointGerm u ∧ (∀ y ∈ D.X, isi_100 D k u y ≤ c ∧ ∀ γ ∈ Γ, u (γ.1 *ᵥ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map ofReal) y ^ k * u y) ∧
      ∀ a, ∀ y ∈ ThetaLevelHypotheses D (l a), (∀ x, SubspaceDivisorData D 1 x y → x ∈ Ω) → isi_100 D k (u - f a) y ≤ 1 / 2
def analytic_lipschitz_on_inner_domain : Prop := ∀ n, ∃ c : ℕ, ∀ D : IsHypersurfacePresentation, D.n ≤ n → ∀ t k f (r : ℝ), differential_height_family_condition D t → t * t = 1 → D.DifferentiablePointGerm f → 0 < k → 0 ≤ r →
  (∀ y ∈ ThetaLevelHypotheses D t, isi_100 D k f y ≤ 1) → ∀ x ∈ ThetaLevelHypotheses D t, ∀ y ∈ ThetaLevelHypotheses D t, SubspaceDivisorData D r x y → |isi_100 D k f x - isi_100 D k f y| ≤ c * k * r
def theta_relation_ideal_1 (D' : IsHypersurfacePresentation) (g : Matrix (Fin D'.n) (Fin D.n) ℝ) : Prop := g.rank = D.n ∧ D.n = D'.n ∧
  (∀ x, g * ad D.L ℝ x = ad D'.L ℝ (g *ᵥ x) * g) ∧ g *ᵥ D.y₀ ∈ D'.X
def coordinate_field_generation : Prop := ∀ D₀ m ρ ψ a z t₀ e, valuative_differential_condition D₀ → Pair D₀ m ρ ψ a z t₀ e → hypersurface_valuation_condition D₀ → ∀ n,
  ∃ 𝓜 : Finset (Σ D₁ : IsHypersurfacePresentation, Fin 2 → transform_compatible D₁.n ℝ), (∀ p ∈ 𝓜, (∀ i, differential_height_family_condition p.1 (p.2 i) ∧ p.2 i * p.2 i = 1 ∧ p.2 i *ᵥ p.1.y₀ = p.1.y₀) ∧
    ∀ v ∈ p.1.pp p.1.y₀, (∀ i, p.2 i *ᵥ v = -v) → v = 0) ∧ ∃ c : ℕ, ∀ D ι X, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
    ∃ p ∈ 𝓜, ∃ (g : Matrix _ _ ℝ) (t : Fin 2 → transform_compatible D.n ℚ), theta_relation_ideal_1 p.1 D g ∧
      (∀ i, t i * ι = ι * t₀ i ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * t i = t i * ω) ∧ bifiltration_and_deriv_compatibility_of_over (t i) * g = g * p.2 i) ∧ ∀ Z : ℕ, 0 < Z →
      ∃ l : {q : Fin 2 × transform_compatible D.n ℚ // rational_matrix_bound_2 ((X + Z + 2) ^ c) q.2 ∧ ∃ α, D.OrderedFamilyIso D α ∧ bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D ∧ q.2 * α = α * t q.1} → _,
        (∀ q, bifiltration_and_deriv_compatibility_of_over q.1.2 * g = g * l q) ∧ CentralizerChartConditions p.1 p.2 {y ∈ p.1.X | WronskianValuationBounds D Z (g *ᵥ y)} 1 (1 / Z) (fun q => q.1.1) l
          fun q q' => {y ∈ ThetaLevelHypotheses p.1 (l q) ∩ ThetaLevelHypotheses p.1 (l q') | D.sd (g *ᵥ y) = 0 ∧ ∃ N ≤ (X + Z + 2) ^ c ^ 2, D.BoundedCoefficientFamily (g *ᵥ y) N}
def polynomial_method_hypothesis : Prop := ∀ n, ∃ c : ℕ, ∀ D : IsHypersurfacePresentation, D.n ≤ n → valuative_differential_condition D → ∀ (t : transform_compatible D.n ℚ) (B k κ : ℕ) f, D.OrderedFamilyIso D t → t * t = 1 →
  rational_matrix_bound_2 B t → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ B → 0 < k → D.DifferentiablePointGerm f → (∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over t), isi_100 D k f y ≤ 1 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul B,
    γ.1.map Int.cast * t = t * γ.1.map Int.cast → f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ k * f y) →
  ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over t), ¬ WronskianValuationBounds D ((B + k + κ + 2) ^ c) y → isi_100 D k f y ≤ Real.exp (-κ)
def polynomial_witness_bound : Prop := ∀ (D₁ : IsHypersurfacePresentation) (t₁ : transform_compatible D₁.n ℝ) (P : transform_compatible D₁.n ℝ), differential_height_family_condition D₁ t₁ → t₁ * t₁ = 1 → t₁ *ᵥ D₁.y₀ = D₁.y₀ →
  (∀ W : Submodule ℝ (complex_coordinate_condition D₁.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D₁.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₁.pp D₁.y₀, t₁ *ᵥ v = v → ad D₁.L ℝ v *ᵥ x ∈ W) → W = ⊥) → P ≠ 0 → P * P = P →
  (∀ x, P * ad D₁.L ℝ x = ad D₁.L ℝ x * P) → ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) g (X Z k : ℕ) f, valuative_differential_condition D → theta_relation_ideal_1 D₁ D g →
    (∀ ω : transform_compatible D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)) → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X → 0 < k → D₁.DifferentiablePointGerm f →
    (∀ y ∈ ThetaLevelHypotheses D₁ t₁, isi_100 D₁ k f y ≤ 1) → ∀ x ∈ ThetaLevelHypotheses D₁ t₁, WronskianValuationBounds D Z (g *ᵥ x) →
      ∃ y ∈ ThetaLevelHypotheses D₁ t₁, WronskianValuationBounds D ((X + 2) ^ c) (g *ᵥ y) ∧ isi_100 D₁ k f x ≤ (X + Z + 2) ^ (c * k) * isi_100 D₁ k f y
def bounded_complex_family {κ : Type} (B : ℝ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger B (s * x i)
def AffineLieMorphism (B : ℕ) (t l : transform_compatible D.n ℚ) : Prop := rational_matrix_bound_2 B l ∧ ∃ α, D.OrderedFamilyIso D α ∧ bifiltration_and_deriv_compatibility_of_over α ∈ BoundedCentralizerWitness D ∧ l * α = α * t
def GermExpressionBound (B : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := WronskianValuationBounds D B y ∧ D.sd y = 0 ∧ ∃ N ≤ B, D.BoundedCoefficientFamily y N
def determinant_product_equations {D₀ : IsHypersurfacePresentation} (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (t₀ : Fin 2 → transform_compatible D₀.n ℚ) (t : Fin 2 → transform_compatible D.n ℚ) : Prop :=
  ∀ i, t i * ι = ι * t₀ i ∧ ∀ ω ∈ matrix_sequence_congruence D, ω * t i = t i * ω
def differential_integrality_condition_2 : Prop := ∀ D₀ m ρ ψ a z t₀ e, valuative_differential_condition D₀ → Pair D₀ m ρ ψ a z t₀ e → ∀ n, ∃ c w : ℕ, 0 < w ∧ ∀ D ι X t, valuative_differential_condition D → D.n ≤ n →
  bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → ∃ fr : Fin 2 → transform_compatible D.n ℚ → complex_coordinate_condition D.n ℝ → ℂ,
    (∀ (D₁ : IsHypersurfacePresentation) g (t₁ : Fin 2 → transform_compatible D₁.n ℝ), theta_relation_ideal_1 D₁ D g → (∀ i, bifiltration_and_deriv_compatibility_of_over (t i) * g = g * t₁ i) → g *ᵥ D₁.y₀ = aeval_eq_zero_iff_of_prime_relation ι D₀.y₀ → ∃ η > 0,
      ∀ B h (l : Fin 2 → transform_compatible D.n ℚ) (l₁ : Fin 2 → transform_compatible D₁.n ℝ) y,
      h ∈ BoundedCentralizerWitness D₁ → (∀ i, AffineLieMorphism D B (t i) (l i) ∧ bifiltration_and_deriv_compatibility_of_over (l i) * g = g * l₁ i ∧ rational_matrix_point_condition D₁ η h (t₁ i) (l₁ i) ∧ aeval_eq_zero_iff_of_prime_relation (l i) y = y) → GermExpressionBound D B y →
        bounded_complex_family ((X + B + 2) ^ c) fun i => fr i (l i) y) ∧
    ∀ i B l, AffineLieMorphism D B (t i) l → (∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → fr i l y ≠ 0 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, bounded_complex_family ((X + B + 2) ^ c)
        ![fr i (γ.1.map Int.cast * l * γ⁻¹.1.map Int.cast) (arithmeticAction_1 γ y), D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ w * fr i l y]) ∧
      ∀ M k, 0 < M → 3 ∣ M → ∃ r ≤ (X + B + M + k + 2) ^ c, ∃ φ : Fin r → complex_coordinate_condition D.n ℝ → ℂ,
        (∀ f, (D.DifferentiablePointGerm f ∧ (∃ (C : ℝ) (j : ℕ), ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), ‖f y‖ ≤ C * (1 + ‖y‖) ^ j) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul M,
          γ.1.map Int.cast * l = l * γ.1.map Int.cast → ∀ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l),
            f (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (γ.1.map Int.cast) y ^ (w * k) * f y) ↔
          D.DifferentiablePointGerm f ∧ ∃ f' ∈ Submodule.span ℂ (Set.range φ), Set.EqOn f f' (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l))) ∧
        ∀ B', B ≤ B' → ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B' y →
          bounded_complex_family ((X + B' + M + k + 2) ^ c) fun o : Option (Fin r) => o.elim (fr i l y ^ k) (φ · y)
def parametric_polynomial_prime_condition : Prop := ∀ n w₀, 0 < w₀ → ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) (X M : ℕ), D.n ≤ n → valuative_differential_condition D → |(scaled_mul_mem_filtration D.L ℤ).det| ≤ X → 0 < M → 3 ∣ M →
  M ≤ X → ∃ w r, 0 < w ∧ w₀ ∣ w ∧ w + r ≤ (X + 2) ^ c ∧ ∃ z : complex_coordinate_condition D.n ℝ → Fin r → ℂ,
    (∀ f, D.OrthogonalTripotentDecomposition M w f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X) ∧
    (∀ y ∈ D.X, ∀ y' ∈ D.X, SiegelGeometry.HomogeneousEliminationData (z y) (z y') → ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y) ∧
    (∀ y, D.PowerSeriesIntegralModel y → ∀ s : ℂ, (∀ i, deriv (fun t => z (y t) i) 0 = s * z (y 0) i) →
      ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0) ∧ ∀ k, (∀ f, D.OrthogonalTripotentDecomposition M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) ∧
      ∀ (j : ℕ) (f : Fin j → complex_coordinate_condition D.n ℝ → ℂ), (∀ i, D.OrthogonalTripotentDecomposition M (w * k) (f i)) → LinearIndependent ℂ (fun i (y : D.X) => f i y) →
        j ≤ (X + 2) ^ c * (k + 1) ^ mollify_support_and_fderiv D.L D.y₀
def even_theta_independence (S : DerivationEmbeddingInvariance) : Prop := ∀ D₀ m ρ ψ a z t₀ e, valuative_differential_condition D₀ → Pair D₀ m ρ ψ a z t₀ e → hypersurface_valuation_condition D₀ → ∀ n, ∃ c w₀ : ℕ, 0 < w₀ ∧
  ∀ D ι X t M w, valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → 0 < M → 3 ∣ M → 0 < w → w₀ ∣ w → (∃ f, D.OrthogonalTripotentDecomposition M w f ∧
    ∃ y ∈ D.X, f y ≠ 0) → ∃ (r : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), integral_matrix_candidates D M w ((S.C D).θ M) z ∧
      LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧
      (∀ B l y, AffineLieMorphism D B (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D B y → z y ≠ 0 → bounded_complex_family ((X + M + w + B + 2) ^ c) (z y)) ∧
      ∀ k f, D.OrthogonalTripotentDecomposition M k f → (∀ l y, AffineLieMorphism D ((X + M + k + 2) ^ c) (t 0) l → aeval_eq_zero_iff_of_prime_relation l y = y → GermExpressionBound D ((X + M + k + 2) ^ c) y → f y = 0) →
        ∀ y ∈ D.X, f y = 0

end finite_scale_index.W
