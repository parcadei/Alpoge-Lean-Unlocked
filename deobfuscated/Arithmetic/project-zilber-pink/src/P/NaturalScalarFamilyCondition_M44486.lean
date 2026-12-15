import P.ExistsLocalAnalyticTest_M73067

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.idempotent_component_hom
open Matrix Complex Filter Topology Asymptotics
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv Ari_100 valuation_neighborhood_condition SiegelGeneratorStep)
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding valuative_differential_condition BoundedArithmeticTheta BoundedAlgebraicInteger bounded_complex_family Le LieFactorIsomorphism TaggedMatrixPreservation integral_matrix_candidates AnalyticLocalSection)
open polynomial_differentiation_condition_1 (has_valuation_pullback_bounds)
open E (Equ_100 compatible_group_actions)
open indexed_polynomial_row (ThetaOrbitSeparation is_weight_form Sig_100 uniform_number_field_property_2 local_test_polynomial_differential_condition)
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (Alg_100)

def indexed_substitution_condition : Prop := ∀ p (v : Pad_200 p) (k : Equ_100) (ι κ : Type) [Fintype κ] (s : Finset ι) (a : ι → ℂ) (b : ι → κ → ℂ) (w : ℕ)
  (B H T : ℝ), FiniteDimensional ℚ k → 0 ≤ B → 0 ≤ H → (∀ i ∈ s, a i ≠ 0 ∧ Le B w (a i) (b i) ∧ bounded_complex_family H (b i)) →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ k, σ z = z) → ∃ i ∈ s, v.ν (σ (a i)) ≤ (⨆ j, v.ν (σ (b i j))) ^ w * (p : ℝ) ^ (-T)) →
    T ≤ 2 * Module.finrank ℚ k * s.card * (B + w * H)
def bounded_arithmetic_theta_after_scaling : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (k : ℕ) (a : A → ℂ) (b : A → κ → ℂ), W.Int X Set.univ k a b →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Alg_100, σ z = z) → ∀ x ∈ X, ∃ x' ∈ X, ∃ s : ℂ, σ ∘ b x = s • b x' ∧ σ (a x) = s ^ k * a x') →
    ∃ (d : ℕ) (B : ℝ), 0 < d ∧ BoundedArithmeticTheta X B k (fun x => d * a x) b
def analytic_prime_condition_6 : Prop := (∀ (D : IsHypersurfacePresentation) (c : holds_after_finite_extension.HomogeneousConePresentation D) f, ∀ v ∈ c.Ω, ∀ m,
    valuation_neighborhood_condition D f (c.pt v) m ↔ (fun w => f (c.pt w)) =O[𝓝 v] fun w => ‖w - v‖ ^ m) ∧
  ∀ N (φ : (Fin N → ℂ) → ℂ) v m, AnalyticAt ℂ φ v → (φ =O[𝓝 v] (fun w => ‖w - v‖ ^ (m + 1)) ↔
    φ v = 0 ∧ ∀ a, (fun w => fderiv ℂ φ w (Pi.single a 1)) =O[𝓝 v] fun w => ‖w - v‖ ^ m)

def uniform_projective_property : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y y' u (N m w : ℕ) (ι : Type) (F F' : ι → complex_coordinate_condition D.n ℝ → ℂ), 0 < N → 3 ∣ N →
  σ (C.ζ 3) = C.ζ 3 → C.GaloisLevelCompatibility σ y y' u → (∀ i, D.OrthogonalTripotentDecomposition N w (F i) ∧ D.OrthogonalTripotentDecomposition N w (F' i)) → (∀ x ∈ D.X, ∃ i, F i x ≠ 0) →
  (∀ x x', C.conjugate_orbit_condition σ u N x x' → HomogeneousEliminationData (fun i => σ (F i x)) fun i => F' i x') → ∀ i, valuation_neighborhood_condition D (F i) y m → valuation_neighborhood_condition D (F' i) y' m
def conjugate_theta_scaling_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) N k, 0 < N → 3 ∣ N → RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k → ∃ r, 0 < r ∧ ∀ σ y y' u κ B f,
  σ (C.ζ 3) = C.ζ 3 → C.GaloisLevelCompatibility σ y y' u → D.OrthogonalTripotentDecomposition N (k * (r * κ)) f → (∀ x ∈ D.X, Le B (r * κ) (f x) (C.θ 3 x)) →
    ∃ f', D.OrthogonalTripotentDecomposition N (k * (r * κ)) f' ∧ ∀ x x', C.conjugate_orbit_condition σ u N x x' →
      ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ f' x' = s ^ (r * κ) * σ (f x)
def polynomial_specialization_condition_7 : Prop := ∀ (D : IsHypersurfacePresentation) (κ : Type) [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) N k w n B (ψ : Fin n → complex_coordinate_condition D.n ℝ → ℂ),
  (∀ i, D.OrthogonalTripotentDecomposition N k fun x => θ x i) → (∀ i, D.DifferentiablePointGerm (ψ i) ∧ BoundedArithmeticTheta D.X B w (ψ i) θ) → ∀ r, 0 < r → ∃ (e : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ), 0 < e ∧
    D.OrthogonalTripotentDecomposition N (k * (r * (e * n * w))) f ∧ ∀ x ∈ D.X, Le (r * (e * n * B)) (r * (e * n * w)) (f x) (θ x) ∧
      (f x = 0 → ∃ γ ∈ D.norm_kronecker_eq_mul N, ∃ i, ψ i (arithmeticAction_1 γ x) = 0) ∧
      ∀ m, (∀ γ ∈ D.norm_kronecker_eq_mul N, ∃ i, valuation_neighborhood_condition D (ψ i) (arithmeticAction_1 γ x) m) → valuation_neighborhood_condition D f x (r * (e * m))
def SubspaceDivisorData (D : IsHypersurfacePresentation) (p E N : ℕ) : Set (transform_compatible D.n ℚ) := {g | D.Hom D g ∧ (∃ j, p ^ j ≤ E ∧ polynomial_ideal_point_set_condition (p ^ j) g) ∧ Eqv p N g 1}
def polynomial_method_condition : Prop := ∀ (D : IsHypersurfacePresentation) (p E N : ℕ), p.Prime → N.Coprime p →
  (∀ g ∈ SubspaceDivisorData D p E N, ∀ γ ∈ D.norm_kronecker_eq_mul 3, pairing_condition_of_abs_det_le γ.1 * g * pairing_condition_of_abs_det_le γ⁻¹.1 ∈ SubspaceDivisorData D p E N ∧ (γ ∈ D.norm_kronecker_eq_mul N → pairing_condition_of_abs_det_le γ.1 * g ∈ SubspaceDivisorData D p E N)) ∧
  ∃ s : Finset (transform_compatible D.n ℚ), s.card ≤ E ^ (2 * D.n ^ 2) ∧ ↑s ⊆ SubspaceDivisorData D p E N ∧
    ∀ g ∈ SubspaceDivisorData D p E N, ∃ γ ∈ D.norm_kronecker_eq_mul N, ∃ g₀ ∈ s, g = pairing_condition_of_abs_det_le γ.1 * g₀
def intermediate_field_matrix_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ y u (p E N : ℕ), p.Prime → Ari_100 p N → C.GaloisLevelCompatibility σ y y u →
  ∀ g' ∈ SubspaceDivisorData D p E N, ∃ g ∈ SubspaceDivisorData D p E N, C.conjugate_orbit_condition σ u N (aeval_eq_zero_iff_of_prime_relation g y) (aeval_eq_zero_iff_of_prime_relation g' y)

variable (S : DerivationEmbeddingInvariance)
def exists_vanishing_component_of_large_order : Prop := ∀ D, has_valuation_pullback_bounds D → ∃ c : ℕ, ∀ (X B : ℝ) N k x y p (v : Pad_200 p) (E n w m : ℕ) (ψ : Fin n → complex_coordinate_condition D.n ℝ → ℂ), Ari_100 p N →
  (S.C D).GeneratedFunctionAlgebra k x → (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y X → (Module.finrank ℚ k + E : ℝ) ≤ X → 0 ≤ B →
  SiegelGeneratorStep (S.C D) v E N x y → (∀ i, D.DifferentiablePointGerm (ψ i) ∧ BoundedArithmeticTheta D.X B w (ψ i) ((S.C D).θ 3)) →
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ u u₀, compatible_group_actions (S.C D) k y u → compatible_group_actions (S.C D) k x u₀ → ConjugatePeriodLattice N (u N * γ.1) (u₀ N) →
    ∃ i, valuation_neighborhood_condition D (ψ i) (arithmeticAction_1 γ x) m) → n * (w + B) * (X + 2) ^ c < m → ∃ g ∈ SubspaceDivisorData D p E N, ∃ i, ψ i (aeval_eq_zero_iff_of_prime_relation g y) = 0
def analytic_prime_condition_3 : Prop := indexed_substitution_condition → uniform_projective_property → conjugate_theta_scaling_condition → polynomial_specialization_condition_7 → polynomial_method_condition → intermediate_field_matrix_condition_2 → local_test_polynomial_differential_condition S → exists_vanishing_component_of_large_order S

def Int_100 {D₀ D : IsHypersurfacePresentation} {infinite_place_bounds_1 κ : Type} [Fintype infinite_place_bounds_1] (θ : complex_coordinate_condition D₀.n ℝ → infinite_place_bounds_1 → ℂ) (z : complex_coordinate_condition D.n ℝ → κ → ℂ) (α : ThetaOrbitSeparation D₀ D) (w w' : ℕ)
    (B : ℝ) : Prop := D₀.Hom D α ∧ 0 < w ∧ 0 < w' ∧ 0 ≤ B ∧ ∃ j, D₀.DifferentiablePointGerm j ∧ (∀ x ∈ D₀.X, j x ≠ 0) ∧
  ∀ i, BoundedArithmeticTheta D₀.X B w' (fun x => j x * z (aeval_eq_zero_iff_of_prime_relation α x) i ^ w) θ
def annihilator_analytic_continuation : Prop := ∀ (D₀ D : IsHypersurfacePresentation) (infinite_place_bounds_1 κ : Type) [Fintype infinite_place_bounds_1] [Fintype κ] (θ : _ → infinite_place_bounds_1 → ℂ) (z : _ → κ → ℂ) (α : ThetaOrbitSeparation D₀ D) w w' B,
  Int_100 θ z α w w' B → (∀ x ∈ D₀.X, ∀ η, 0 ≤ η → z (aeval_eq_zero_iff_of_prime_relation α x) ≠ 0 → bounded_complex_family η (θ x) → bounded_complex_family (B + w' * η) (z (aeval_eq_zero_iff_of_prime_relation α x))) ∧
    ∀ k B' F, D.DifferentiablePointGerm F → BoundedArithmeticTheta D.X B' k F z → ∃ ψ, D₀.DifferentiablePointGerm ψ ∧ BoundedArithmeticTheta D₀.X (w * B' + k * B) (k * w') ψ θ ∧
      ∀ x ∈ D₀.X, (ψ x = 0 → F (aeval_eq_zero_iff_of_prime_relation α x) = 0) ∧ ∀ m, valuation_neighborhood_condition D F (aeval_eq_zero_iff_of_prime_relation α x) m → valuation_neighborhood_condition D₀ ψ x m
def NaturalScalarFamilyCondition {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) : Prop := ∃ y ∈ D.X, ∃ η, bounded_complex_family η (C.θ 3 y)
def arithmetic_field_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) r w (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) Δ, NaturalScalarFamilyCondition C → TaggedMatrixPreservation D 3 w z Δ → integral_matrix_candidates D 3 w (C.θ 3) z →
  ∃ (ρ : ℂ) (d k : ℕ) (B : ℝ), ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ LieFactorIsomorphism D.X B d k w (fun x => ρ • z x) (C.θ 3)
def bounded_integral_lie_matrix_realization : Prop := ∀ D₀, has_valuation_pullback_bounds D₀ → NaturalScalarFamilyCondition (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), valuative_differential_condition D → D.n ≤ n → bounded_presentation_embedding D₀ D ι X X →
  ∃ (r w : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ), TaggedMatrixPreservation D 3 w z ((X + 2) ^ c) ∧ integral_matrix_candidates D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, AnalyticLocalSection D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, bounded_presentation_embedding D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      Int_100 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def analytic_prime_condition : Prop := polynomial_differentiation_condition_1.differential_valuation_condition_3 → arithmetic_field_condition_2 → annihilator_analytic_continuation → polynomial_differentiation_condition_1.even_theta_size_condition S → bounded_integral_lie_matrix_realization S ∧ local_test_polynomial_differential_condition S

def parametric_polynomial_prime_condition : Prop := ∀ n, ∃ c : ℕ, ∀ (D : IsHypersurfacePresentation) Γ M Z Ξ, D.n ≤ n → Sig_100 D Γ M → uniform_number_field_property_2 D Γ Z Ξ → ∀ j k : ℕ, (Z + 2) ^ c * (j + 1) ≤ k →
  ∃ f : Fin (Ξ.card * j ^ mollify_support_and_fderiv D.L D.y₀) → complex_coordinate_condition D.n ℝ → ℂ, (∀ i, is_weight_form D Γ k (f i)) ∧
    ∀ a : _ → ℂ, (∀ y ∈ Ξ, valuation_neighborhood_condition D (fun x => ∑ i, a i * f i x) y k) → a = 0

end finite_scale_index.idempotent_component_hom
