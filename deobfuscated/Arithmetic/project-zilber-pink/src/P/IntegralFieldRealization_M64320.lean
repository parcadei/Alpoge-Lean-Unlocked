import P.BoundedFormSystem_M97678
import P.NumberFieldCoordinateConditions_M89191
import P.AuxiliaryPolynomialBounds_M62117

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialSpan_4
open finite_scale_index finite_scale_index.IsHypersurfacePresentation MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open IntegralExtensionTheory (PeriodGrowthBounds)
open RationalBoxApproximation (AdicLiftingConditions DifferentialHeightData)

section
variable {κ μ : Type} [Fintype μ] {N : ℕ} (Φ : MvPolynomial (κ ⊕ Option μ) ℂ)
def ev (x : κ → ℂ) (t₀ : ℂ) (t : μ → ℂ) : ℂ := eval (Sum.elim x fun o => o.elim t₀ t) Φ
def IntegralFieldRealization (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ t₀ t, ev Φ x t₀ t = ∏ q, (t₀ - t ⬝ᵥ u q)
def bilinear_indexed_matrix (j : ℕ) (x : κ → ℂ) (u : Fin N → μ → ℂ) : Prop := ∀ s : ℂ, s ≠ 0 → IntegralFieldRealization Φ (s • x) (s ^ j • u)
variable (D : IsHypersurfacePresentation) (M k : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin N → μ → ℂ)
def orbit_approximation (γ : matrix_transformation_group D.n) (q q' : Fin N) : Prop := ∀ y ∈ D.X, u (arithmeticAction_1 γ y) q = D.automorphy_factor_pow_ne_zero_and_continuous (analytic_on_complex_ball.local_parameter D γ) y ^ k • u y q'
def HomogeneousMonomialCircuit : Prop := (∀ q a, (u · q a) ∈ D.affine_pullback_mem) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul M, ∃ e : Equiv.Perm (Fin N), ∀ q, orbit_approximation D k u γ q (e q)
def IterateGrowthBounds (Γ : Subgroup (matrix_transformation_group D.n)) (o : Fin N) : Prop := HomogeneousMonomialCircuit D M k u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ Γ ≤ D.norm_kronecker_eq_mul M ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul M, γ ∈ Γ ↔ orbit_approximation D k u γ o o) ∧ ∀ q, ∃ γ ∈ D.norm_kronecker_eq_mul M, orbit_approximation D k u γ o q
variable [Fintype κ] (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (j : ℕ)
def LocalAutomorphismCompatibility : Prop := (∀ y ∈ D.X, bilinear_indexed_matrix Φ j (θ y) (u y)) ∧ ∃ C : ℝ, ∀ y ∈ D.X, ‖u y‖ ≤ C * ‖θ y‖ ^ j
end
def mixed_monomial_coordinate {κ μ : Type} (𝒯 : Finset (Finset κ)) (j : ℕ) (x : κ → ℂ) (v : μ → ℂ) (c : {p : κ // {p} ∈ 𝒯} × (κ ⊕ μ)) : ℂ :=
  c.2.elim (fun i => x c.1 ^ j * x i) fun a => x c.1 * v a
section
variable (D : IsHypersurfacePresentation) (Γ : Subgroup (matrix_transformation_group D.n)) (w : ℕ) {ι : Type} [Fintype ι] (Z : complex_coordinate_condition D.n ℝ → ι → ℂ)
def EquivariantDomainMap : Prop := ∀ i φ, φ ∈ D.affine_pullback_mem → AdicLiftingConditions D Γ (w * i) φ → ∀ x ∈ D.X, ∃ (e : ℕ) (P Q : MvPolynomial ι ℂ), P.IsHomogeneous (e + i) ∧
  Q.IsHomogeneous e ∧ eval (Z x) Q ≠ 0 ∧ ∀ y ∈ D.X, φ y * eval (Z y) Q = eval (Z y) P
structure BoundedProductRing (b : ℕ) : Prop where
  exists_valuation_comparison_family : ∀ i, D.DifferentiablePointGerm (Z · i) ∧ AdicLiftingConditions D Γ w (Z · i) ∧ analytic_on_complex_ball.has_normalized_inverse_data D w (Z · i)
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, HomogeneousEliminationData (Z x) (Z y) → ∃ γ ∈ Γ, y = arithmeticAction_1 γ x
  prime_degree_bounds_map_cast_int_matrix : ∃ S : Set ι, (∀ y ∈ D.X, ∃ p ∈ S, Z y p ≠ 0) ∧ ∀ z : ι → ℂ, (∃ p ∈ S, z p ≠ 0) →
    (∀ i (P : MvPolynomial ι ℂ), P.IsHomogeneous i → (∀ y ∈ D.X, eval (Z y) P = 0) → eval z P = 0) → z ∈ PeriodGrowthBounds D.X Z
  bounded_polynomial_projection : bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X Z)
end
def derivation_tower_condition (P : ∀ (D : IsHypersurfacePresentation) (_ _ r : ℕ), (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → Finset (Finset (Fin r)) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) M k r θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → DifferentialHeightData D M θ k → P D M k r θ 𝒯
def Pair {n : ℕ} (L : IntegralLieBracket n) (J : Fin n → ℝ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r r' : ℕ) (Θ : Fin r' → DifferentialGeneratingSystem L J → ℂ) (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) (g : Fin r → Fin r') (ζ : ℂ) (Z : (Fin n → ℝ) → Fin r' → ℂ),
    g.Injective ∧ BoundedFormSystem L J Θ Λ R ζ ∧ ProjectiveImageCriterion L J θ M R ζ ∧
      ∀ y ∈ prime_quotient_substitution_relations L J, con_100 L J Θ {y} = PeriodGrowthBounds {y} Z ∧ con_100 L J θ {y} = PeriodGrowthBounds {y} fun x => Z x ∘ g

def exists_section_separating_translates : Prop := derivation_tower_condition fun D M k r _ _ => ∀ Γ ≤ D.norm_kronecker_eq_mul M, ∀ b w, ContainsSpecialLinear_1 b → D.n ≤ b → r ≤ b → k ≤ b → A 1 b ≤ w → ∀ y ∈ D.X,
  ∃ f ∈ D.affine_pullback_mem, AdicLiftingConditions D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.norm_kronecker_eq_mul M, β ∉ Γ → f (arithmeticAction_1 β y) = 0
def exists_iterate_growth_bounds : Prop := ∀ (D : IsHypersurfacePresentation) M w d, ∀ Γ ≤ D.norm_kronecker_eq_mul M, 3 ∣ M → Γ.relIndex (D.norm_kronecker_eq_mul M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, polynomial_differentiation_condition_1.FilteredRationalSection D Γ 1 w (f · i)) → AdjointGeneratingTriple.LieStructureConstants D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.affine_pullback_mem, AdicLiftingConditions D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.norm_kronecker_eq_mul M, β ∉ Γ → f (arithmeticAction_1 β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.norm_kronecker_eq_mul M)) → Fin m → ℂ), ∃ o, IterateGrowthBounds D M w u Γ o
def substitution_intermediate_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) M k (κ μ : Type) [Fintype μ] (θ : _ → κ → ℂ) j N (u : _ → Fin N → μ → ℂ), DifferentialHeightData D M θ k → HomogeneousMonomialCircuit D M (k * j) u →
  ∃ Φ : MvPolynomial (κ ⊕ Option μ) ℂ, Φ.totalDegree ≤ N * (j + 1) ∧ ∀ y ∈ D.X, bilinear_indexed_matrix Φ j (θ y) (u y)
def coordinate_ratio_analyticity_and_matrix_ode : Prop := ∀ (κ μ : Type) [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) x (u : Fin N → μ → ℂ), IntegralFieldRealization Φ x u →
  (∀ v, (∀ t, ev Φ x (t ⬝ᵥ v) t = 0) ↔ ∃ q, v = u q) ∧ (u.Injective → (∃ t, Function.Injective fun q => t ⬝ᵥ u q) ∧
    ∀ u' : Fin N → μ → ℂ, IntegralFieldRealization Φ x u' ↔ ∃ e : Equiv.Perm (Fin N), u' = u ∘ e) ∧ ∀ t q,
      ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t = ∏ q' ∈ Finset.univ.erase q, (t ⬝ᵥ u q - t ⬝ᵥ u q') ∧
        ∀ a, ev (pderiv (.inr (some a)) Φ) x (t ⬝ᵥ u q) t = -(u q a * ev (pderiv (.inr none) Φ) x (t ⬝ᵥ u q) t)
def signed_level_compact_cover_criterion : Prop := ∀ e (κ μ : Type) [Fintype κ] [Fintype μ] N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ) (x : (Fin e → ℂ) → κ → ℂ) w u₀,
  AnalyticAt ℂ x w → IntegralFieldRealization Φ (x w) u₀ → u₀.Injective → (∀ᶠ v in 𝓝 w, ∃ u : Fin N → μ → ℂ, IntegralFieldRealization Φ (x v) u) →
    ∃ u : _ → Fin N → μ → ℂ, AnalyticAt ℂ u w ∧ u w = u₀ ∧ ∀ᶠ v in 𝓝 w, IntegralFieldRealization Φ (x v) (u v)
def lattice_pair_integral_polynomial_condition : Prop := ∀ e (σ I : Type) [Fintype σ] [Finite I] [Nonempty I] (Ω : Set (Fin e → ℂ)) (S : (Fin e → ℂ) → Set (σ → ℂ)), IsOpen Ω →
  Convex ℝ Ω → (∀ w ∈ Ω, ∃ g : I → (Fin e → ℂ) → σ → ℂ, (∀ i, AnalyticAt ℂ (g i) w) ∧ (Function.Injective fun i => g i w) ∧
    ∀ᶠ v in 𝓝 w, S v = Set.range (g · v)) → ∃ g, AnalyticOnNhd ℂ g Ω ∧ ∀ v ∈ Ω, g v ∈ S v
def polynomial_valuation_test_1 : Prop := ∀ (D : IsHypersurfacePresentation) M k (κ μ : Type) [Fintype κ] [Fintype μ] (θ : _ → κ → ℂ) j N (Φ : MvPolynomial (κ ⊕ Option μ) ℂ),
  (∀ i, D.OrthogonalTripotentDecomposition M k (θ · i)) → (∀ y ∈ D.X, θ y ≠ 0 ∧ ∃ u : Fin N → μ → ℂ, u.Injective ∧ bilinear_indexed_matrix Φ j (θ y) u) →
    ∃ u : _ → Fin N → μ → ℂ, HomogeneousMonomialCircuit D M (k * j) u ∧ (∀ y ∈ D.X, Function.Injective (u y)) ∧ LocalAutomorphismCompatibility Φ D u θ j
def prime_distribution_condition_2 : Prop := ∀ (σ : Type) [Fintype σ] R t (S : (σ → ℂ) → Prop) (E : (σ → ℂ) × (σ → ℂ) → Prop), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → t ≤ R →
  bounded_automorphy_condition R S → bounded_automorphy_condition R E → (∀ a : Fin (t + 1) → σ → ℂ, (∀ i, S (a i)) → ∃ i l, i ≠ l ∧ E (a i, a l)) →
    ∀ a, S a → ∃ a', S a' ∧ dependent_automorphy_entries ℂ (A 9 R) a' ∧ (E (a, a') ∨ E (a', a))
def eventual_derivation_bound_comparison : Prop := derivation_tower_condition fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinear_1 b → D.n + r + j + N + m ≤ b → uniform_size_condition D M b →
  bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ) → IterateGrowthBounds D M (k * j) u Γ o → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o', ZeroFreePolydisc (A 20 b) Φ ∧ IterateGrowthBounds D M (k * j) u' Γ o' ∧ LocalAutomorphismCompatibility Φ D u' θ j
def analytic_relation_polynomials : Prop := derivation_tower_condition fun D M k r θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, 0 < j → ContainsSpecialLinear_1 b →
  r + j + m ≤ b → bounded_automorphy_condition b (· ∈ PeriodGrowthBounds D.X θ) → ZeroFreePolydisc b Φ → IterateGrowthBounds D M (k * j) u Γ o → LocalAutomorphismCompatibility Φ D u θ j →
    BoundedProductRing D Γ (k * (j + 1)) (fun y => mixed_monomial_coordinate 𝒯 j (θ y) (u y o)) (A 1 b)
def independent_multiples_small_span_bound : Prop := derivation_tower_condition fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → IterateGrowthBounds D M (k * j) u Γ o →
  EquivariantDomainMap D Γ (k * (j + 1)) fun y => mixed_monomial_coordinate 𝒯 j (θ y) (u y o)
def bounded_forms_realizing_point_cones : Prop := ∀ b, ContainsSpecialLinear_1 b → ∃ ζ, ∀ (D : IsHypersurfacePresentation), ∀ Γ ≤ D.norm_kronecker_eq_mul 1, ∀ w (ι : Type) [Fintype ι] (Z : _ → ι → ℂ) r (e : Fin r ≃ ι), 0 < w →
  w + r ≤ b → BoundedProductRing D Γ w Z b → EquivariantDomainMap D Γ w Z → ∃ Θ : Fin r → DifferentialGeneratingSystem D.L D.y₀ → ℂ, BoundedFormSystem D.L D.y₀ Θ Γ (A 20 b) ζ ∧
    ∀ y ∈ D.X, con_100 D.L D.y₀ Θ {y} = PeriodGrowthBounds {y} fun x => Z x ∘ e
def polynomial_degree_condition_11 : Prop := ∀ n (L : IntegralLieBracket n) J r (θ : Fin r → DifferentialGeneratingSystem L J → ℂ) Λ R ζ Γ V, BoundedFormSystem L J θ Λ R ζ → Λ ≤ Γ → Closed_1 L J Γ V →
  ∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), complex_intermediate_field_bound D K ∧ ζ ∈ K ∧ height_region_condition L J θ K δ V
def paired_principal_open_realization : Prop := box_parametrization_principle fun L J M s => ∀ Γ, sta_100 L J Γ s → Pair L J (Γ ⊓ norm_kronecker_eq_mul L J M) M (exists_integral_lift_of_integer s)
def analytic_differential_bound : Prop := exists_section_separating_translates → exists_iterate_growth_bounds → eventual_derivation_bound_comparison → analytic_relation_polynomials → independent_multiples_small_span_bound → bounded_forms_realizing_point_cones → ∀ F, EffectiveMatrixTransfer F → AdjointGeneratingTriple.square_corner_polynomial_condition F → paired_principal_open_realization
def complex_family_condition : Prop := polynomial_degree_condition_11 → paired_principal_open_realization → FiltrationBreakpoints → bounded_form_zilber_pink_height_bound

end PolynomialMethods.PolynomialSpan_4
