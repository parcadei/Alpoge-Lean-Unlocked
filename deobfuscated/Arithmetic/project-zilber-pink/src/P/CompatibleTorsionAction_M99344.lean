import P.PadicValuationCondition_M04749
import P.SubobjectUltraproduct_M88591

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {M : ℕ} (a : AnalyticLocalSection v C s M)
def SamePowerClasses {M' : ℕ} (a' : AnalyticLocalSection v C s M') (η : a'.R →+* a.R) : Prop := (∀ i, η (a'.t i) = a.t i ∧ ∀ c, η (a'.A i c) = a.A i c) ∧ Over a a' η 1 1
def CompatibleTorsionAction (a' : AnalyticLocalSection v C s M) (h : a.R) (η : a.R →+* a'.R) : Prop := SamePowerClasses a' a η ∧ IsUnit (η h) ∧
  (∀ r, ∃ r₀ k, (p : a'.R) ∣ η h ^ k * r - η r₀) ∧ (∀ r, (p : a'.R) ∣ η r → (p : a.R) ∣ r) ∧
  (∀ x y E, a.power_series_evaluation_condition (RingHom.comp x η) y E → a'.power_series_evaluation_condition x y E) ∧ ∀ (T : Type) [CommRing T] (f : a.R →+* T),
    IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! f' : a'.R →+* T, f'.comp η = f
variable (v C s) {l : ℕ} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M))
structure PrimeToLevelCover {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (IntegerRingDomain C s K N)) (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) : Prop where
  all : ∀ a ∈ 𝒜 3, ∀ x, ∃ y E, a.power_series_evaluation_condition x y E
  cover : ∀ M y, M.Coprime p → admissible_real_coordinates v C y → ∃ a ∈ 𝒜 (3 * M), ∃ x E, a.power_series_evaluation_condition x y E
  exists_pullback_evaluation : ∀ M d α y, ∀ b ∈ 𝒜 (3 * M), ∀ x' E', M.Coprime p → d.Coprime p → WeightedPullbackData D D d α → y ∈ D.X → b.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α y) E' →
    ∃ a ∈ 𝒜 (3 * M * d ^ 2), ∃ x η c, (∃ E, a.power_series_evaluation_condition x y E) ∧ x.comp η = x' ∧ Over a b η c α
  fn : ∀ M, ∀ a ∈ 𝒜 M, ∃ i f, SmoothCoordinateFrame a i f ∧ analytic_function_algebra a i f ∧ ∀ g, has_normalized_inverse_data v C M i g → ∃ (n : ℕ) (c : Fin n → v.V) (h : Fin n → a.R),
    ∀ x y E, a.power_series_evaluation_condition x y E → g y = (∑ l, c l * x (h l) : v.V)
  analytic_at_orbit_coordinates : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
    (ξ : a.R →+* LaurentSeries k), (∃ T ∈ C.𝒯 3, ∀ j ∈ T, ξ (f j) ≠ 0 ∧ ∀ j', ξ (f j') ≠ 0 → (ξ (f j)).order ≤ (ξ (f j')).order) →
    ∃ b ∈ 𝒜 M, ∃ c ∈ 𝒜 M, ∃ η η' g g' coordinate_values, ∃ ζ : b.R →+* PowerSeries k, Over c a η g 1 ∧ Over c b η' g' 1 ∧
      RingHom.comp coordinate_values η = ξ ∧ RingHom.comp coordinate_values η' = (algebraMap (PowerSeries k) (LaurentSeries k)).comp ζ
  fin : ∀ M : ℕ, M.Coprime p → ∃ 𝓕 ⊆ 𝒜 (3 * M), 𝓕.Finite ∧ ∀ y, admissible_real_coordinates v C y → ∃ a ∈ 𝓕, ∃ x E, a.power_series_evaluation_condition x y E
  of_frobenius_congruence : ∀ (e : ℕ) i y, 0 < e → ScaledLaurentMonomialData v C i y → (∀ j, v.V.valuation ((C.θ 3 y j / C.θ 3 y i) ^ p ^ e - C.θ 3 y j / C.θ 3 y i) < 1) →
    ∃ a ∈ 𝒜 3, ∃ x E, a.power_series_evaluation_condition x y E ∧ ∀ f, v.V.valuation ((x f : ℂ) ^ p ^ e - x f) < 1
  eta : ∀ M, ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale
  split_frame_polynomial_bound : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ x y E x' y' E', a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x' y' E' →
    ∃ g ∈ growth_subalgebra.G H ⊤ (⊤ : Subring ℂ), E' = g * E
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.power_series_evaluation_condition x y E → b.power_series_evaluation_condition x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.power_series_evaluation_condition x'' y E''
  analytic_matrix_criterion_1 : ∀ g ∈ 𝒢, ∀ (x : g.R →+* v.V) y E, g.power_series_evaluation_condition (v.V.subtype.comp x) y E → ∃ a ∈ 𝒜 3, ∃ (j : g.R →+* a.R) (x' : a.R →+* v.V),
    x'.comp j = x ∧ (∀ i, j (g.t i) = a.t i ∧ ∀ c, j (g.A i c) = a.A i c) ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - j r₀) ∧
      ∀ ξ y' E', a.power_series_evaluation_condition ξ y' E' ↔ g.power_series_evaluation_condition (v.V.subtype.comp (ξ.comp j)) y' E'
  exists_finite_valuation_neighborhood : ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3, ∀ i f f', SmoothCoordinateFrame a i f → SmoothCoordinateFrame b i f' → ∀ (A : Type) [CommRing A] (ξ : a.R →+* A) (coordinate_values : b.R →+* A),
    IsAdicComplete (Ideal.span {(p : A)}) A → IsDomain (A ⧸ Ideal.span {(p : A)}) → (∀ j, ξ (f j) = coordinate_values (f' j)) →
    ∃ c ∈ 𝒜 3, ∃ η η' g g' ζ, Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp ζ η = ξ ∧ RingHom.comp ζ η' = coordinate_values
  sg : Adj_101 v C s 𝒜
  tg : admissible_local_sections 𝒜
  aeval_option_map_eq_zero_iff : local_section_family_condition 𝒜
  dom : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ ∃ x y E, a.power_series_evaluation_condition x y E
  loc : ∀ M, ∀ a ∈ 𝒜 M, ∀ h, ¬ (p : a.R) ∣ h → ∃ a' ∈ 𝒜 M, ∃ η, CompatibleTorsionAction a a' h η
  norm_kronecker_eq_mul : ∀ M, ∀ a ∈ 𝒜 M, (∃ M', M = 3 * M' ∧ M'.Coprime p) ∧ ∃ b ∈ 𝒜 3, ∃ j : b.R ≃+* a.R, SamePowerClasses a b j.toRingHom
  adic_lifting_of_twisted_difference : ∀ σ (σ' : v.V →+* v.V) M y₀ h_loc_24971 u₀, v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisLevelCompatibility σ y₀ h_loc_24971 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∃ c ∈ 𝒜 3, ∃ j : c.R ≃+* b.R, SamePowerClasses b c j.toRingHom ∧ SamePowerClasses a c (j.trans ι).toRingHom) ∧
      ∀ x y E y' u, a.power_series_evaluation_condition x y E → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) (u₀ M) → ∃ E', b.power_series_evaluation_condition ((σ'.comp x).comp ι.toRingHom) y' E'
  specialization_norm_condition : local_section_root_condition 𝒜 r m c 𝔱
  up : SubobjectUltraproduct 𝒜
  ring_family_condition : local_section_family_condition_1 𝒜
variable (Φ : ∀ {M} (a : AnalyticLocalSection v C s M), (a.R →+* a.R) → transform_compatible s.N a.R)
structure QuadraticValuationEstimates (c : complex_coordinate_condition D.n ℝ) (δ : transform_compatible D.n ℚ) : Prop where
  linear_map_comp_zero : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ, Lift a φ → projective_residue_value a φ (Φ a φ)
  iso : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ c ∈ 𝒜 3, ∀ (ι : b.R ≃+* a.R) (j : c.R ≃+* b.R), SamePowerClasses b c j.toRingHom →
    SamePowerClasses a c (j.trans ι).toRingHom → ∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ
  nat : ∀ M M', ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M', ∀ η c α d, d.Coprime p → WeightedPullbackData D D d α → Over a b η c α → ∀ φ, Lift b φ → ∃ φ', Lift a φ' ∧
    φ'.comp η = η.comp φ ∧ (Φ b φ).map η * c.1 = c.1.map φ' * Φ a φ'
  ord : ∀ a ∈ 𝒜 3, ∀ φ, Lift a φ → RingBifiltration (Φ a φ) → ∀ x y E, a.power_series_evaluation_condition x y E →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, DifferentialGeneratingSystem v C (δ * pairing_condition_of_abs_det_le γ.1) y ∧ EtaleSolution a a p φ (Φ a φ) (δ * pairing_condition_of_abs_det_le γ.1) x y
  can : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ x y E, Lift a φ → a.power_series_evaluation_condition x y E →
    IsUnit (x (Matrix.of fun c c' : {c // s.w c = 2} => Φ a φ c.1 c'.1).det) →
    ∃ b ∈ 𝒜 M, ∃ η c x' φ', Over b a η c 1 ∧ (∃ E', b.power_series_evaluation_condition x' y E') ∧ RingHom.comp x' η = x ∧ Lift b φ' ∧ RingBifiltration (Φ b φ')
  exists_unique_power_series_lift : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ φ', Lift a φ → Lift a φ' → ∀ q : (Fin s.m → ℕ) → a.R,
    (∀ I, (∏ i, (I i).factorial) • q I = ∏ i, (φ' (a.t i) - φ (a.t i)) ^ I i) → ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
      ∃ Q : transform_compatible s.N a.R, Φ a φ' - (∑ I ∈ Fintype.piFinset fun _ => Finset.range n, q I • (exists_glued_residue_data a (exists_eventual_affine_exponent I)).map φ) * Φ a φ =
        p ^ k • Q
  hs : ∀ M, ∀ a ∈ 𝒜 M, ∀ φ d α x E, Lift a φ → Nat.Coprime d p → WeightedPullbackData D D d α → a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials α c) E →
    IsUnit (x (Matrix.of fun i j : {i // s.w i = 2} => Φ a φ i.1 j.1).det)
  exists_finite_span_of_integral_generators : ∀ a ∈ 𝒜 3, ∀ φ d β x E, Lift a φ → RingBifiltration (Φ a φ) → Nat.Coprime d p → WeightedPullbackData D D d β → a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials β c) E →
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β', WeightedPullbackData D D d β' ∧ δ * pairing_condition_of_abs_det_le γ.1 * β = β' * δ ∧ EtaleSolution a a p φ (Φ a φ) (δ * pairing_condition_of_abs_det_le γ.1) x (trdeg_of_independent_coordinate_polynomials β c)
  inr : preserves_hypersurface v C s H 𝒜 Φ
structure QuadraticCoverEstimates {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (IntegerRingDomain C s K N)) (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) (δ : transform_compatible D.n ℚ) :
    Prop extends PrimeToLevelCover v C s H 𝒜 𝒢 r m c 𝔱, QuadraticValuationEstimates v C s H 𝒜 Φ c δ where
  phi : ∀ M, ∀ a ∈ 𝒜 M, IsDomain (a.R ⧸ Ideal.span {(p : a.R)}) ∧ (∃ x y E, a.power_series_evaluation_condition x y E) ∧ ∀ φ, Lift a φ → projective_residue_value a φ (Φ a φ)
  sig : ∀ σ (σ' : v.V →+* v.V) M y₀ h_loc_24971 u₀, v.theta_ratio_frobenius_congruence σ ∨ v.preserves_tagged_data σ → (∀ x, (σ' x : ℂ) = σ x) → C.GaloisLevelCompatibility σ y₀ h_loc_24971 u₀ → ∀ a ∈ 𝒜 M,
    ∃ b ∈ 𝒜 M, ∃ ι : b.R ≃+* a.R, (∀ i, ι (b.t i) = a.t i ∧ ∀ c, ι (b.A i c) = a.A i c) ∧
      (∀ φ φ', Lift a φ → (∀ f, ι (φ' f) = φ (ι f)) → (Φ b φ').map ι = Φ a φ) ∧
      ∀ x y E y' u, a.power_series_evaluation_condition x y E → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) (u₀ M) → ∃ E', b.power_series_evaluation_condition ((σ'.comp x).comp ι.toRingHom) y' E'
  exists_ring_data : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, SmoothCoordinateFrame a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ power_series_evaluation_condition e g, InvariantPolynomialCorrespondence a ι power_series_evaluation_condition g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', SmoothCoordinateFrame b i' f' → coordinate_integrality_condition_1 a b ι power_series_evaluation_condition g i' f'
def CartierOperator {p : ℕ} (v : PadicComplexValuation p) : Prop := IsAdicComplete (Ideal.span {(p : v.V)}) v.V ∧ padic_valuation_condition_1 v
def even_theta_ideal_condition_1 (S : DerivationEmbeddingInvariance) : Prop := ∀ D c 𝔱, ContainsSpecialLinear_1 D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (K : IntermediateField ℚ ℂ) (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), s.L = H.L ∧ growth_subalgebra.Std H ∧
  (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧ 0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ IsFiniteOrbitCover (S.C D) s 𝒢 ∧
  ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ → ∀ v : PadicComplexValuation p, (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    ((∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1) → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ ∧
      (CartierOperator v → ∃ 𝒜 Φ, QuadraticCoverEstimates v (S.C D) s H 𝒜 Φ 𝒢 r (3 * m) c 𝔱 δ))

end finite_scale_index.integral_matrix_polynomial_bound
