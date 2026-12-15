import P.IsFiniteOrbitCover_M71388
import P.PolynomialListBounds_M38413

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

variable {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (s : ValuativeRankOneBounds) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
  (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R)
def preserves_hypersurface : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), Lift a φ →
  ∃ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def Adj_101 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : transform_compatible s.N ℂ), WeightedPullbackData D D d α → a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x₁ (trdeg_of_independent_coordinate_polynomials α y) E₁ → C.GaloisLevelCompatibility σ y y' u →
    C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u₁ → ScaledFiltrationCompatibility u u₁ α β → a.power_series_evaluation_condition (σ'.comp x) y' E' → b.power_series_evaluation_condition (σ'.comp x₁) (trdeg_of_independent_coordinate_polynomials β y') E₁' →
    E₁ * intermediate_field_of_polynomial_hypotheses α = k * E → E₁' * intermediate_field_of_polynomial_hypotheses β = k.map σ * E'
def intermediate_ideal_condition : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V) M, v.theta_ratio_frobenius_congruence σ → (∀ x, (σ' x : ℂ) = σ x) →
  ∀ a ∈ 𝒜 M, ∀ a' ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ b' ∈ 𝒜 M, ∀ (ι : b.R ≃+* a.R) (ι' : b'.R ≃+* a'.R),
  (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) → (∀ i, ι' (b'.t i) = a'.t i ∧ ∀ c, ι' (b'.A i c) = a'.A i c) →
  ∀ u₀ h_arg_1085, (∀ x y E y' u, a.power_series_evaluation_condition x y E → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) u₀ → ∃ E', b.power_series_evaluation_condition ((σ'.comp x).comp ι.toRingHom) y' E') →
  (∀ x y E y' u, a'.power_series_evaluation_condition x y E → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) h_arg_1085 → ∃ E', b'.power_series_evaluation_condition ((σ'.comp x).comp ι'.toRingHom) y' E') →
  ∀ d α β x y E x' E' y₁ u u' E₁ E₁' (Γ : transform_compatible s.N ℂ), WeightedPullbackData D D d α → a.power_series_evaluation_condition x y E → a'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' → C.GaloisLevelCompatibility σ y y₁ u →
    C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y₁) u' → ScaledFiltrationCompatibility u u' α β → ConjugatePeriodLattice M (u M) u₀ → ConjugatePeriodLattice M (u' M) h_arg_1085 →
    b.power_series_evaluation_condition ((σ'.comp x).comp ι.toRingHom) y₁ E₁ → b'.power_series_evaluation_condition ((σ'.comp x').comp ι'.toRingHom) (trdeg_of_independent_coordinate_polynomials β y₁) E₁' →
    E' * intermediate_field_of_polynomial_hypotheses α = Γ * E → E₁' * intermediate_field_of_polynomial_hypotheses β = Γ.map σ * E₁
structure CoprimePullbackConditions {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (IntegerRingDomain C s K N)) (c : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) : Prop
    extends LocalSectionContinuity C s v H 𝒢 δ 𝒜 Φ where
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → WeightedPullbackData D D d α → a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_finite_span_of_integral_generators : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → RingBifiltration (Φ a φ) → Nat.Coprime d p → WeightedPullbackData D D d β → a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials β c) E →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β', WeightedPullbackData D D d β' ∧ δ * pairing_condition_of_abs_det_le γ.1 * β = β' * δ ∧ EtaleSolution a a p φ (Φ a φ) (δ * pairing_condition_of_abs_det_le γ.1) x (trdeg_of_independent_coordinate_polynomials β c)
  inr : preserves_hypersurface v C s H 𝒜 Φ
  sg : Adj_101 v C s 𝒜
  ring_condition_6 : intermediate_ideal_condition v C s 𝒜
  tg : admissible_local_sections 𝒜
  aeval_option_map_eq_zero_iff : local_section_family_condition 𝒜
def even_theta_ideal_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), s.L = H.L ∧ growth_subalgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, CoprimePullbackConditions v (S.C D) s H 𝒜 Φ 𝒢 c δ))

end finite_scale_index.integral_matrix_polynomial_bound
