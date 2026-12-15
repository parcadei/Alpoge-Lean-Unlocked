import P.InvariantPolynomialCorrespondence_M99124

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix MvPolynomial NumberField

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (s : ValuativeRankOneBounds) (K : IntermediateField ℚ ℂ) (N : ℕ)
structure IntegerRingDomain where
  R : Type
  [ring : CommRing R]
  dom : IsDomain R
  o : 𝓞 K →+* R
  un : IsUnit (N : R)
  t : Fin s.m → R
  exists_unique_adic_variable_lift : (eval₂Hom o t).Etale
  d : Fin s.m → Derivation ℤ R R
  dt : ∀ i j, d i (t j) = if i = j then 1 else 0
  A : Fin s.m → complex_coordinate_condition s.N R
  is_algebraic_of_forall_valuation_subrings : ∀ i j a, d i (A j a) - d j (A i a) = (ad s.L R (A i) *ᵥ A j) a
  translated_coordinate_estimate : IsUnit (Matrix.of fun i j => A i (s.low j).1).det
  i : Fin (C.r 3)
  f : Fin (C.r 3) → R
  exists_bounded_eliminant_of_invariant_family : ∃ T ∈ C.𝒯 3, ∀ j ∈ T, IsUnit (f j)
  eta : ∃ h : Rˣ, h.1 ∈ Subring.closure (Set.range o ∪ Set.range f) ∧
    (Subring.closure (insert h⁻¹.1 (Set.range o ∪ Set.range f))).subtype.Etale
  power_series_evaluation_condition : (R →+* ℂ) → complex_coordinate_condition D.n ℝ → Matrix (Fin s.N) (Fin D.n) ℂ → Prop
  all : ∀ x, (∃ y E, power_series_evaluation_condition x y E) ↔ ∀ a, x (o a) = (a : K)
  fr : ∀ x y E, power_series_evaluation_condition x y E → y ∈ D.X ∧ Frame s y E ∧ (∀ j, x (f j) * C.θ 3 y i = C.θ 3 y j) ∧ ∀ y' E', power_series_evaluation_condition x y' E' ↔
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y ∧ E' * γ.1.map (Int.cast : ℤ → ℂ) = E
  analytic_comp_along_curve : ∀ x y E w, power_series_evaluation_condition x y E → D.PowerSeriesIntegralModel w → w 0 = y → ∃ (ξ : ℂ → R →+* ℂ) (F : ℂ → Matrix (Fin s.N) (Fin D.n) ℂ), ξ 0 = x ∧ F 0 = E ∧
    ∀ᶠ z in nhds (0 : ℂ), power_series_evaluation_condition (ξ z) (w z) (F z) ∧ (∀ h, DifferentiableAt ℂ (ξ · h) z) ∧ ∀ c k, HasDerivAt (F · c k)
      ((ad s.L ℂ (∑ j, deriv (ξ · (t j)) z • fun c' => ξ z (A j c')) * F z) c k) z
attribute [instance] IntegerRingDomain.ring
variable {K N}
structure IsFiniteOrbitCover (𝒢 : Set (IntegerRingDomain C s K N)) : Prop where
  fin : 𝒢.Finite ∧ FiniteDimensional ℚ K ∧ C.ζ 3 ∈ K
  gen : ∀ y ∈ D.X, ∃ g ∈ 𝒢, ∃ x E, g.power_series_evaluation_condition x y E
  local_orbit_comparison : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : PadicComplexValuation p) y, admissible_real_coordinates v C y → ∃ g ∈ 𝒢, ∃ x E, g.power_series_evaluation_condition x y E ∧ ∀ r, x r ∈ v.V
  exists_independent_descent : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ (σ : ℂ ≃+* ℂ) d α β x x' y y' E E' F F' u u' (c : transform_compatible s.N ℂ), (∀ a ∈ K, σ a = a) → WeightedPullbackData D D d α →
    C.GaloisLevelCompatibility σ y y' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u' → ScaledFiltrationCompatibility u u' α β → g.power_series_evaluation_condition x y E → g'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' →
    g.power_series_evaluation_condition (σ.toRingHom.comp x) y' F → g'.power_series_evaluation_condition (σ.toRingHom.comp x') (trdeg_of_independent_coordinate_polynomials β y') F' → E' * intermediate_field_of_polynomial_hypotheses α = c * E → F' * intermediate_field_of_polynomial_hypotheses β = c.map σ * F
  int : ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ (v : PadicComplexValuation p), ∀ d ∈ filtered_action_condition D.n p, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ α x x' y E E' (c : transform_compatible s.N ℂ),
    WeightedPullbackData D D d α → g.power_series_evaluation_condition x y E → g'.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' → (∀ r, x r ∈ v.V) → (∀ r, x' r ∈ v.V) → E' * intermediate_field_of_polynomial_hypotheses α = c * E → ∀ i j, c i j ∈ v.V
variable {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
structure LocalSectionContinuity (𝒢 : Set (IntegerRingDomain C s K N)) (δ : transform_compatible D.n ℚ) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
    (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R) : Prop extends LocalSectionIntersection v C s H δ 𝒜 Φ where
  analytic_matrix_criterion_1 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.power_series_evaluation_condition (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.power_series_evaluation_condition ξ y' E' ↔ g.power_series_evaluation_condition (v.V.subtype.comp (ξ.comp j)) y' E'
  exists_finite_valuation_neighborhood : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', SmoothCoordinateFrame a i f → SmoothCoordinateFrame b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (coordinate_values : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = coordinate_values (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = coordinate_values
def theta_intermediate_field_condition (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), s.L = H.L ∧ growth_subalgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧
  ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, LocalSectionContinuity (S.C D) s v H 𝒢 δ 𝒜 Φ))
def valuation_ideal_condition_2 : Prop := growth_subalgebra.box_parametrization_principle fun H c Λ => ∀ (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ) ν (s : Finset _), c < p → ϖ.1 = p →
  (∀ i, |H.wt i ⬝ᵥ ν| ≤ 1) → (∀ i, i ∈ s ↔ H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν = 1) → Set.encard {S : Set (transform_compatible _ ℚ_[p]) |
    ∃ k ∈ growth_subalgebra.G H Λ (PadicInt.subring p), S = (k * H.exists_uniform_valuation_bound_of_is_algebraic ν ϖ * ·) '' growth_subalgebra.G H Λ (PadicInt.subring p)} < (2 * p ^ s.card : ℕ)

end finite_scale_index.integral_matrix_polynomial_bound
