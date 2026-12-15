import P.IsIntegralOfPrimeLocalTests_M50111
import P.DifferentialHeightData_M93254

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open MvPolynomial
open W (BoundedAlgebraicInteger)

abbrev AnalyticActionHypotheses : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev quadratic_form_smul_sub : Subring ℂ := SiegelGeometry.F.Alg_100.toSubring
section
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R) (δ : σ → Derivation ℂ R R)
  (𝔇 : MvPolynomial σ ℂ) (d : ℕ)
def automorphy_factor_norm_bounds (K : Subring ℂ) : MvPolynomial σ K →+* R := eval₂Hom ((algebraMap ℂ R).comp K.subtype) x
def complex_scalar_tuple_condition (K : Subring ℂ) (r : R) : Prop := (automorphy_factor_norm_bounds x K).IsIntegralElem r
def iterated_twisted_derivation : List σ → R →ₗ[ℂ] R
  | [] => .id
  | i :: l => (δ i).toLinearMap ∘ₗ iterated_twisted_derivation l - ((l.length : R) * aeval x (pderiv i 𝔇)) • iterated_twisted_derivation l
structure GradedDomain : Prop where
  dom : IsDomain R ∧ ∀ r, complex_scalar_tuple_condition x ⊤ r
  transfer_invariant_valuation_predicate : 1 ∈ V 0 ∧ (∀ i, x i ∈ V 1) ∧ ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k)
  ind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0
  aev_100 : ∀ i, (∀ k, ∀ r ∈ V k, δ i r ∈ V (k + d)) ∧ δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0
  exists_continuous_polynomial_divided_difference : 𝔇.IsHomogeneous (d + 1) ∧ aeval x 𝔇 ≠ 0 ∧ ∀ μ, 𝔇.coeff μ ∈ AnalyticActionHypotheses
def FinitelyGeneratedRelAlgClosedBase (T : Set R) (n : ℕ) : Prop := ∀ f : Fin (n + 1) → R, (∀ i, f i ∈ T) →
  ∃ P : Fin (n + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0
def filtered_span_condition (Δ ν : ℕ) : Prop := FinitelyGeneratedRelAlgClosedBase x Set.univ ν ∧ ∃ R₀ : Subalgebra ℂ R, (∀ i, x i ∈ R₀) ∧ FinitelyGeneratedRelAlgClosedBase x R₀ Δ ∧ ∀ k, ∀ r ∈ V k,
  ∃ m : Multiset R, r ∈ m ∧ ∀ j, (m.map fun a => Polynomial.X - Polynomial.C a).prod.coeff j ∈ R₀
variable [Fintype σ]
def ConjugateIntegralOrder (B : ℝ) (k : ℕ) (r : R) : Prop := ∀ (τ : ℂ ≃+* ℂ) (χ : R →+* ℂ), (∀ c, χ (algebraMap ℂ R c) = τ c) →
  ‖χ r‖ ≤ Real.exp B * ‖χ ∘ x‖ ^ k
variable [DecidableEq σ]
def commutator_invariant_under_normalizer (l : List σ) : ℕ := ∏ i, (l.count i).factorial
def frobenius_descent_of_stable (n : ℕ) (l : List σ) (r : R) : R := ((n : ℂ) ^ (2 * l.length) / commutator_invariant_under_normalizer l) • iterated_twisted_derivation x δ 𝔇 l r
def RelativelyClosedPullbackField (n : ℕ) (P B : ℝ) (k : ℕ) (F : R) : Prop := F ∈ V k ∧ ∀ l, complex_scalar_tuple_condition x AnalyticActionHypotheses (frobenius_descent_of_stable x δ 𝔇 n l F) ∧
  ConjugateIntegralOrder x (B + l.length * P) (k + l.length * d) (frobenius_descent_of_stable x δ 𝔇 n l F)
variable {m : ℕ} (φ : Fin m → R) (κ : Fin m → ℕ)
def exists_finite_bihomogeneous_relations (k : ℕ) : Set R := {g | ∃ (a : Fin m) (μ : σ →₀ ℕ), μ.degree + κ a = k ∧ g = aeval x (monomial μ (1 : ℂ)) * φ a}
def PlaneCurveParametrizationData (K : Set ℂ) (k : ℕ) (r : R) : Prop := r ∈ AddSubmonoid.closure {u | ∃ c ∈ K, ∃ g ∈ exists_finite_bihomogeneous_relations x φ κ k, u = c • g}
structure GradedVanishingFiltration {A : Type} (ev : A → ℂ → R →ₐ[ℂ] ℂ) (O : A → ℕ → Ideal R) : Prop where
  hom : ∀ y t k, ∀ r ∈ V k, ev y t r = t ^ k * ev y 1 r
  ord : ∀ y, O y 0 = ⊤ ∧ ∀ j, ∀ r ∈ O y (j + 1), r ∈ O y j ∧ ev y 1 r = 0
  aev_100 : ∀ y j k, ∀ r ∈ V k, (r ∈ O y (j + 1) → ∀ i, δ i r ∈ O y j) ∧
    (ev y 1 (aeval x 𝔇) ≠ 0 → ev y 1 r = 0 → (∀ i, δ i r ∈ O y j) → r ∈ O y (j + 1))
structure NumberFieldGenerationBounds (n : ℕ) (P C : ℝ) (K : IntermediateField ℚ ℂ) : Prop where
  pos : 0 < n ∧ FiniteDimensional ℚ K ∧ ∀ a, complex_scalar_tuple_condition x AnalyticActionHypotheses (φ a)
  gen : ∀ k, (∀ r ∈ V k, complex_scalar_tuple_condition x quadratic_form_smul_sub r → PlaneCurveParametrizationData x φ κ Set.univ k r) ∧ ∀ g ∈ exists_finite_bihomogeneous_relations x φ κ k, RelativelyClosedPullbackField V x δ 𝔇 d n P (C + k * P) k g ∧
    ∀ l, PlaneCurveParametrizationData x φ κ K (k + l.length * d) (iterated_twisted_derivation x δ 𝔇 l g)
end
def representation_family_condition (P : ∀ (_ e : ℕ) {R : Type} [CommRing R] [Algebra ℂ R], (ℕ → Submodule ℂ R) → (Fin (e + 1) → R) →
    (Fin (e + 1) → Derivation ℂ R R) → MvPolynomial (Fin (e + 1)) ℂ → ℕ → Prop) : Prop :=
  ∀ e, ∃ c, ∀ (R : Type) [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) x δ 𝔇 d, GradedDomain V x δ 𝔇 d → P c e V x δ 𝔇 d

def prime_power_window_extension_condition : Prop := representation_family_condition fun _ _ R _ _ V x δ 𝔇 d => AlgebraicIndependent ℂ x ∧ (∀ l l', l.Perm l' → iterated_twisted_derivation x δ 𝔇 l = iterated_twisted_derivation x δ 𝔇 l') ∧
  (∀ k l, ∀ r ∈ V k, iterated_twisted_derivation x δ 𝔇 l r ∈ V (k + l.length * d)) ∧ ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O, GradedVanishingFiltration V x δ 𝔇 ev O →
    ∀ y k j, ∀ r ∈ V k, (∀ l, r ∈ O y (j + l.length) → iterated_twisted_derivation x δ 𝔇 l r ∈ O y j) ∧
      (ev y 1 (aeval x 𝔇) ≠ 0 → (∀ l, l.length < j → ev y 1 (iterated_twisted_derivation x δ 𝔇 l r) = 0) → r ∈ O y j)
def intermediate_field_valuation_compatibility_1 : Prop := representation_family_condition fun _ _ R _ _ V x _ _ _ => (∀ B k r, complex_scalar_tuple_condition x AnalyticActionHypotheses r → ConjugateIntegralOrder x B k r → ∀ (A : Type) (X : Set A) a b,
    (∀ y ∈ X, ∃ χ : R →ₐ[ℂ] ℂ, χ r = a y ∧ χ ∘ x = b y) → W.BoundedArithmeticTheta X B k a b) ∧ ∀ k, ∀ r ∈ V k, complex_scalar_tuple_condition x quadratic_form_smul_sub r → ∃ C, ConjugateIntegralOrder x C k r
def complex_family_condition : Prop := representation_family_condition fun _ _ R _ _ V x δ _ _ => ∀ ν, FinitelyGeneratedRelAlgClosedBase x Set.univ ν → (∀ i r, complex_scalar_tuple_condition x quadratic_form_smul_sub r → complex_scalar_tuple_condition x quadratic_form_smul_sub (δ i r)) ∧
  ∃ (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), (∀ a, φ a ∈ V (κ a) ∧ complex_scalar_tuple_condition x AnalyticActionHypotheses (φ a)) ∧ ∀ k, ∀ r ∈ V k, complex_scalar_tuple_condition x quadratic_form_smul_sub r → PlaneCurveParametrizationData x φ κ quadratic_form_smul_sub k r
def polynomial_atlas_prime_condition : Prop := representation_family_condition fun c _ R _ _ _ x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ (Y C₀ : ℝ), (∀ a, ConjugateIntegralOrder x C₀ (κ a) (φ a) ∧
    ∀ i, PlaneCurveParametrizationData x φ κ quadratic_form_smul_sub (κ a + d) (δ i (φ a))) → (∀ μ, BoundedAlgebraicInteger Y (𝔇.coeff μ)) → (d + 2 : ℝ) ≤ Y →
  ∃ (C : ℝ) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K ∧ ∀ k, ∀ g ∈ exists_finite_bihomogeneous_relations x φ κ k, ∀ l,
    PlaneCurveParametrizationData x φ κ K (k + l.length * d) (iterated_twisted_derivation x δ 𝔇 l g) ∧ ConjugateIntegralOrder x (C + (k + l.length) * Y ^ c) (k + l.length * d) (frobenius_descent_of_stable x δ 𝔇 1 l g)
def scaled_higher_derivation_integrality : Prop := ∀ (F E : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  (A : ValuationSubring F) (π : A) (T : ℕ → E →+ E), ¬ IsUnit π → (∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k) → π ≠ 0 →
  T 0 = AddMonoidHom.id E → (∀ m f g, T m (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g) →
  (∀ m (a : A), IsIntegral A (T m (algebraMap F E a))) → ∀ m f, IsIntegral A f →
    IsIntegral A ((Module.finrank F E * algebraMap F E π ^ 3) ^ (2 * m) * T m f)
def bounded_transcendence_basis_spec : Prop := ∀ (σ F E : Type) [Fintype σ] [DecidableEq σ] [Field F] [Field E] [Algebra (MvPolynomial σ quadratic_form_smul_sub) F]
  [IsFractionRing (MvPolynomial σ quadratic_form_smul_sub) F] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (j : MvPolynomial σ quadratic_form_smul_sub →+* E)
  (i₀ : AnalyticActionHypotheses →+* quadratic_form_smul_sub) (D : σ → Derivation ℤ E E), (∀ p, j p = algebraMap F E (algebraMap _ F p)) → (∀ a, (i₀ a : ℂ) = a) →
  (∀ i p, D i (j p) = j (pderiv i p)) → ∀ (f y : E) (l : List σ) p, (j.comp (map i₀)).IsIntegralElem f →
  commutator_invariant_under_normalizer l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f → j.IsIntegralElem y →
    (j.comp (map i₀)).IsIntegralElem y
def intermediate_field_valuation_condition_74 : Prop := scaled_higher_derivation_integrality → bounded_transcendence_basis_spec
def bounded_frobenius_descent_parameter : Prop := representation_family_condition fun _ _ R _ _ V x δ 𝔇 _ => ∀ Δ ν (m : ℕ) (φ : Fin m → R) (κ : Fin m → ℕ), filtered_span_condition V x Δ ν →
  (∀ a, φ a ∈ V (κ a) ∧ complex_scalar_tuple_condition x AnalyticActionHypotheses (φ a)) → ∃ n, 0 < n ∧ n ≤ ν ^ Δ ∧ ∀ k, ∀ g ∈ exists_finite_bihomogeneous_relations x φ κ k, ∀ l, complex_scalar_tuple_condition x AnalyticActionHypotheses (frobenius_descent_of_stable x δ 𝔇 n l g)
def valuation_field_condition_8 : Prop := prime_power_window_extension_condition → complex_family_condition → bounded_transcendence_basis_spec → bounded_frobenius_descent_parameter
def number_field_generation_of_filtered_span : Prop := representation_family_condition fun c _ R _ _ V x δ 𝔇 d => ∀ (Δ ν : ℕ) (Y : ℝ), filtered_span_condition V x Δ ν → (∀ μ, BoundedAlgebraicInteger Y (𝔇.coeff μ)) →
  d + 2 + Δ + Real.log ν ≤ Y → ∃ (m : ℕ) (φ : Fin m → R), ∃ κ n C K, NumberFieldGenerationBounds V x δ 𝔇 d φ κ n (Y ^ c) C K
def intermediate_valuation_bound_6 : Prop := intermediate_field_valuation_compatibility_1 → complex_family_condition → polynomial_atlas_prime_condition → bounded_frobenius_descent_parameter → number_field_generation_of_filtered_span
def dedekind_field_condition_19 : Prop := representation_family_condition fun _ _ R _ _ V x δ 𝔇 d => ∀ (𝔭 : Ideal R) (J : Finset _) (h : ℕ → ℕ), Monotone h →
  (∀ k, ∀ g ∈ V k, g ∈ 𝔭 → (∀ i ∈ J, δ i g ∈ 𝔭) → ∀ i, δ i g ∈ 𝔭) →
  (∀ k (f : Fin (h k + 1) → R), (∀ i, f i ∈ V k) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∑ i, a i • f i ∈ 𝔭) → ∀ k j,
    ∃ Λ : R →ₗ[ℂ] Fin (j ^ J.card * h (k + j * d)) → ℂ, ∀ r ∈ V k, Λ r = 0 → ∀ l, l.length < j → iterated_twisted_derivation x δ 𝔇 l r ∈ 𝔭
def trace_ratio_polynomial_relation_condition : Prop := representation_family_condition fun _ _ R _ _ V x δ 𝔇 d => ∀ (m : ℕ) (φ : Fin m → R) κ n P C K (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O
  (Ξ : Finset A) (η : ℝ) (N : ℕ), NumberFieldGenerationBounds V x δ 𝔇 d φ κ n P C K → GradedVanishingFiltration V x δ 𝔇 ev O → 0 ≤ P → 0 ≤ η →
  (∀ b ∈ Ξ, ev b 1 (aeval x 𝔇) ≠ 0 ∧ W.bounded_complex_family η (ev b 1 ∘ x)) → ∃ C' : ℝ, ∀ (k j q ρ : ℕ) (Λ : R →ₗ[ℂ] Fin ρ → ℂ)
    (E : Fin N → Submodule ℂ R), 0 < q → V k ≤ Submodule.span ℂ {r ∈ V k | complex_scalar_tuple_condition x quadratic_form_smul_sub r} →
    (∀ r ∈ V k, Λ r = 0 → ∀ b ∈ Ξ, r ∈ O b j) → (∀ t, ∃ f : Fin ((q + 1) * ρ + 1) → R, (∀ i, f i ∈ V k) ∧
      ∀ a : _ → ℂ, ∑ i, a i • f i ∈ E t → a = 0) →
    ∃ F, RelativelyClosedPullbackField V x δ 𝔇 d n P (C' + k * (P + 1) + (k + j) * (P + (d + 1) * η) / q) k F ∧ (∀ b ∈ Ξ, F ∈ O b j) ∧ ∀ t, F ∉ E t
def valuation_extension_criterion_24 : Prop := E.analytic_matrix_condition_5 → prime_power_window_extension_condition → trace_ratio_polynomial_relation_condition
def number_field_analytic_bound_criterion : Prop := representation_family_condition fun _ _ R _ _ V x δ 𝔇 d => ∀ N, ∃ C : ℝ, ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) n P B k F j,
  GradedVanishingFiltration V x δ 𝔇 ev O → T.card ≤ N → 0 < n → 0 ≤ P → RelativelyClosedPullbackField V x δ 𝔇 d n P B k F → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∉ O b j) →
  ∃ G ∈ V (k + j * d), complex_scalar_tuple_condition x AnalyticActionHypotheses G ∧ ConjugateIntegralOrder x (C + B + j * P) (k + j * d) G ∧ (∀ b ∈ T, ev b 1 G ≠ 0) ∧
    ∀ y i, F ∈ O y (i + j) → G ∈ O y i
def intermediate_field_valuation_condition_65 : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0
def bounded_homogeneous_vanishing_form : Prop := representation_family_condition fun _ e R _ _ V x δ 𝔇 _ => ∀ (A : Type) (ev : A → ℂ → R →ₐ[ℂ] ℂ) O (T : Finset A) ν k, ∀ F ∈ V k,
  GradedVanishingFiltration V x δ 𝔇 ev O → FinitelyGeneratedRelAlgClosedBase x Set.univ ν → 0 < k → F ≠ 0 → (∀ b ∈ T, ev b 1 (aeval x 𝔇) ≠ 0 ∧ F ∈ O b k) →
  ∃ j ≤ (e + 1) * ν, ∃ Ψ : MvPolynomial _ ℂ, Ψ ≠ 0 ∧ Ψ.IsHomogeneous j ∧ ∀ b ∈ T, ev b 1 (aeval x Ψ) = 0
def field_restriction_property : Prop := prime_power_window_extension_condition → intermediate_field_valuation_condition_65 → bounded_homogeneous_vanishing_form

end finite_scale_index.IntegralFieldExtensions_4
