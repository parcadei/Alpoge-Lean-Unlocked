import P.WittCoordinateLift_M18870
import P.ParameterIdentities_M61594

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra
open Matrix MvPolynomial NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField
open valuation_matrix_subring (OrderedFamilyIso)
open Subring (inclusion)

def eq_one_of_centralizer_action : Prop := ∀ D : IsHypersurfacePresentation, (∀ M, ∀ γ ∈ D.norm_kronecker_eq_mul M, WeightedPullbackData D D 1 (pairing_condition_of_abs_det_le γ.1) ∧ ConjugatePeriodLattice M γ.1 1 ∧ (∀ y, trdeg_of_independent_coordinate_polynomials (D := D) (D' := D) (pairing_condition_of_abs_det_le γ.1) y = arithmeticAction_1 γ y) ∧
    ∀ M', ConjugatePeriodLattice M' γ.1 1 → γ ∈ D.norm_kronecker_eq_mul M') ∧ (∀ d α, WeightedPullbackData D D d α → IsUnit α ∧ WeightedPullbackData D D d α⁻¹ ∧ (∀ d' β, WeightedPullbackData D D d' β → WeightedPullbackData D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.norm_kronecker_eq_mul (M * d ^ 2), ∃ γ' ∈ D.norm_kronecker_eq_mul M, α * pairing_condition_of_abs_det_le γ.1 = pairing_condition_of_abs_det_le γ'.1 * α) ∧
  (∀ d M, ThresholdIndexedPath M → ∃ A : Finset (transform_compatible D.n ℚ), ∀ α, WeightedPullbackData D D d α → ∃ β ∈ A, ∃ γ ∈ D.norm_kronecker_eq_mul M, α = pairing_condition_of_abs_det_le γ.1 * β) ∧
  ∀ d α, WeightedPullbackData D D d α → (∀ x, ∀ y ∈ D.X, fib_100.centralizes_rational_vector D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, fib_100.centralizes_rational_vector D y a) → α *ᵥ a = a) → α = 1
def intermediate_field_matrix_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ d α y y' u, WeightedPullbackData D D d α → C.GaloisLevelCompatibility σ y y' u →
  (∀ y'' u'', C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) y'' u'' → ∃ β, WeightedPullbackData D D d β ∧ ScaledFiltrationCompatibility u u'' α β ∧ y'' = trdeg_of_independent_coordinate_polynomials β y') ∧
  (∀ y'' y₁ u'' β, C.GaloisLevelCompatibility σ y₁ y'' u'' → ScaledFiltrationCompatibility u u'' α β → (∀ β', ScaledFiltrationCompatibility u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, fib_100.centralizes_rational_vector D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → ConjugatePeriodLattice M (u M) 1 → ConjugatePeriodLattice M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, pairing_condition_of_abs_det_le A = (d : ℚ) • α → pairing_condition_of_abs_det_le B = (d : ℚ) • β → ∀ M, 0 < M → ConjugatePeriodLattice M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, WeightedPullbackData D D d β → pairing_condition_of_abs_det_le A = (d : ℚ) • α → pairing_condition_of_abs_det_le B = (d : ℚ) • β → ThresholdIndexedPath M → ConjugatePeriodLattice 3 w 1 → ConjugatePeriodLattice (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u'' ∧ ScaledFiltrationCompatibility u u'' α β ∧ ConjugatePeriodLattice M (u'' M) w
def valued_field_generation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (p : ℕ) [Fact p.Prime] (v : PadicComplexValuation p) σ d α β y y' x x' u u', FilteredCoefficientConditions p v.V → WeightedPullbackData D D d α →
  C.GaloisLevelCompatibility σ y y' u → C.GaloisLevelCompatibility σ x x' u' → ScaledFiltrationCompatibility u u' α β → permutation_support_condition v D α → permutation_support_condition v D β

def uniform_hypersurface_condition (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (_ : LocalEvaluationField D C s K) {l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, LocalArithmeticCompatibility W H N → @Q D C s K W l H N
def derivation_bound_principle (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (_ : LocalEvaluationField D C s K) {l : ℕ} (_ : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    PadicComplexValuation p → Prop) : Prop := uniform_hypersurface_condition fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : PadicComplexValuation p), W.GoodReductionPrime N v → Q W H N v
def ThetaDivisionTower : Prop := uniform_hypersurface_condition fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.NumberFieldGenerationBounds O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.WittCoordinateLift y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.WittCoordinateLift y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.WittCoordinateLift y ε → (W.WittCoordinateLift y' ε ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, y' = arithmeticAction_1 γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.EtaleChartExtension V M j S →
    ((∀ (b : S) (c : Alg_100), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.WittCoordinateLift y ε) ∧ ∀ y y', W.WittCoordinateLift y ε → (W.WittCoordinateLift y' ε ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, y' = arithmeticAction_1 γ y)
def independent_multiples_small_span_bound : Prop := uniform_hypersurface_condition fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤), W.d j b a ∈ W.action_mem_iff (W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤)) ∧
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ a b, (W.c j j' (pairing_condition_of_abs_det_le γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (pairing_condition_of_abs_det_le γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, WeightedPullbackData D D d α → W.reduction_parameter_condition ⊤ d ∧ ∀ O, W.reduction_parameter_condition O d → let Q := W.Ari_100 (3 * d ^ 2) ⊓ W.action_mem_iff (W.S j ⊔ W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def finite_place_condition_6 : Prop := uniform_hypersurface_condition fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', bou_100 K σ → WeightedPullbackData D D d α → C.GaloisLevelCompatibility σ y y' u →
  C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials β y') u' → ScaledFiltrationCompatibility u u' α β → WeightedPullbackData D D d β ∧ (∀ a b z, W.IntegralMatrixHypotheses y (W.c j j' α a b) z → W.IntegralMatrixHypotheses y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.IntegralMatrixHypotheses y (W.ζ α l / W.ζ 1 i) z → W.IntegralMatrixHypotheses y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : transform_compatible s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (trdeg_of_independent_coordinate_polynomials α y) → g' * W.E j' (trdeg_of_independent_coordinate_polynomials α y) * intermediate_field_of_polynomial_hypotheses α = k * (g * W.E j y) →
        g'.map σ * W.E j' (trdeg_of_independent_coordinate_polynomials β y') * intermediate_field_of_polynomial_hypotheses β = k.map σ * (g.map σ * W.E j y')
def exists_chart_with_integral_ratios : Prop := derivation_bound_principle fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, WeightedPullbackData D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def multivariate_polynomial_condition_14 : Prop := derivation_bound_principle fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), ThresholdIndexedPath M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, DirectSumDecomposition v.V σ → W.RationalAndLocalMatrixData σ M 1 a a) → ∃ S, W.EtaleChartExtension v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def BoundedProjectionData {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (W : LocalEvaluationField D C s K) (j j' : Fin W.n) (α : transform_compatible D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def number_field_local_estimate : Prop := derivation_bound_principle fun {D C _ _} W _ _ _ p _ v => ∀ j, W.EtaleChartExtension v.V 3 j (W.S j) ∧ (∀ M S, W.EtaleChartExtension v.V M j S →
    (∀ j', W.EtaleChartExtension v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.norm_kronecker_eq_mul 3, W.EtaleChartExtension v.V M j (W.pS (pairing_condition_of_abs_det_le γ.1) S)) ∧
    ∀ σ y y' u Ψ, DirectSumDecomposition v.V σ → C.GaloisLevelCompatibility σ y y' u → W.AdmissibleSubobjectAction σ u Ψ → W.EtaleChartExtension v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, WeightedPullbackData D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.EtaleChartExtension v.V M j S ∧ BoundedProjectionData W j j' α S ∧
      S ≤ W.action_mem_iff (W.S j ⊔ W.pS α (W.S j') ⊔ algebraic_relation_of_cofinite_specializations W.F v.V.toSubring)) ∧ ∀ S (h : BoundedProjectionData W j j' α S), W.EtaleChartExtension v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.EtaleChartExtension v.V M' j' S' → W.EtaleChartExtension v.V M j (S ⊔ W.pS α S')

def valuation_derivation_principle (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (W : LocalEvaluationField D C s K) {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) {M : ℕ} {R : Type}
    [CommRing R], W.ModularDivisibilityData v M R → Prop) : Prop := derivation_bound_principle fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.ModularDivisibilityData v M R), Q W v δ
def smooth_continuity_condition_3 : Prop := valuation_derivation_principle fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.ModularDivisibilityData v 3 R, δ.WeightedIrreducibilityBounds δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.EtaleSolution x y ↔ W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.EtaleSolution x y) ∧ ∀ y, W.WittCoordinateLift y ((valuation_nat_eq_one_of_comap_eq v x).comp δ.φ) →
      ScaledLaurentMonomialData v C (W.i δ.j) y ∧ ∃ δ' : W.ModularDivisibilityData v M R, δ.WeightedIrreducibilityBounds δ' (.id R) ∧ δ'.EtaleSolution x y) ∧
  (∀ σ y₀ h_loc_24971 u₀, DirectSumDecomposition v.V σ → C.GaloisLevelCompatibility σ y₀ h_loc_24971 u₀ → ∃ δ' : W.ModularDivisibilityData v M R, δ.WeightedIrreducibilityBounds δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.EtaleSolution x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) (u₀ M) → δ'.EtaleSolution x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), GradedFractionGenerators p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.EtaleSolution (x.comp η) y ∧ IsUnit (x r)
def analytic_continuation_hypothesis_1 : Prop := valuation_derivation_principle fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.ModularDivisibilityData v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (coordinate_values : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * coordinate_values (δ'.φ b') = ξ (δ.φ b) * coordinate_values (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.ModularDivisibilityData v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.DifferentialLieComparison δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = coordinate_values) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, WeightedPullbackData D D d α → M' * d ^ 2 ∣ M → BoundedProjectionData W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.EtaleSolution x y → δ'.EtaleSolution (x.comp η') (trdeg_of_independent_coordinate_polynomials α y) → ∃ δ₁ : W.ModularDivisibilityData v M R, δ₁.DifferentialLieComparison δ' α η' ∧ δ₁.EtaleSolution x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.ModularDivisibilityData v M₀ R₀) β η, δ.DifferentialLieComparison δ₀ β η → δ₁.DifferentialLieComparison δ₀ β η
def arithmetic_valuation_condition_2 : Prop := derivation_bound_principle fun {_ C _ K} W _ _ N p _ v => (∀ y, admissible_real_coordinates v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε)) ∧
  (∀ M j S (h : W.EtaleChartExtension v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.WittCoordinateLift y (valuation_nat_eq_one_of_comap_eq v ε) →
    φ.Etale → OrderedFamilyIso (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.ModularDivisibilityData v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.EtaleSolution x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.integer_domain_family_condition N 𝒢 → ∀ M, ThresholdIndexedPath M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.ModularDivisibilityData v M (R a)),
    (∀ y, admissible_real_coordinates v C y → ∃ a x, (δ a).EtaleSolution x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def valuation_height_condition_6 : Prop := valuation_derivation_principle fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), val_166 p ι →
  ∃ (a : AnalyticLocalSection v C s M) (e : R' ≃+* a.R), BaseChangeCompatibility a δ (e.toRingHom.comp ι)
def local_section_map_property (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} (W : LocalEvaluationField D C s K) {p : ℕ} [Fact p.Prime] (v : PadicComplexValuation p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.ModularDivisibilityData v M R) (a : AnalyticLocalSection v C s M), (R →+* a.R) → Prop) : Prop :=
  valuation_derivation_principle fun W _ _ v _ _ _ δ => ∀ a ι, BaseChangeCompatibility a δ ι → Q W v δ a ι
def valuation_product_condition_3 : Prop := local_section_map_property fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.ModularDivisibilityData v M' R') (b : AnalyticLocalSection v _ _ M') ι' (h_loc_230 : R' →+* R), BaseChangeCompatibility b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp h_loc_230) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp h_loc_230 → (∀ α, δ.DifferentialLieComparison δ' α h_loc_230 → ∃ c, Over a b η c α) ∧
    (δ.WeightedIrreducibilityBounds δ' h_loc_230 → (∀ x y, δ.EtaleSolution x y → δ'.EtaleSolution (x.comp h_loc_230) y) → SamePowerClasses a b η)
def paired_representation_bounds_empty : Prop := local_section_map_property fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.power_series_evaluation_condition x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.power_series_evaluation_condition x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    SmoothCoordinateFrame a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, SmoothCoordinateFrame a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.power_series_evaluation_condition x y E → z.comp (algebraMap _ _) = valuation_nat_eq_one_of_comap_eq v x → W.WittCoordinateLift y (z.comp κ)
def measure_coordinate_condition : Prop := derivation_bound_principle fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F (complex_valuation_subring v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : transform_compatible _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.WittCoordinateLift y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.IntegralMatrixHypotheses y (q.1 β') (z q)) ↔ ∃ γ ∈ D.norm_kronecker_eq_mul 3, β'.1 = pairing_condition_of_abs_det_le γ.1 * β

def local_valuation_hypothesis_2 : Prop := uniform_hypersurface_condition fun {_ C s _} W _ _ N => W.valuation_embedding_condition_2 N → ∃ 𝒢, W.integer_domain_family_condition N 𝒢 ∧ IsFiniteOrbitCover C s 𝒢
abbrev SelfAdjointLieProjection {A P : Prop} (_ : A → P) : Prop := P
def uniform_local_cover_condition (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {N l p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l)
    (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) (𝒢 : Set (IntegerRingDomain C s K N)), (PrimeToLevelCover v C s H 𝒜 𝒢 0 0 0 ⊥ → PrimeToLevelCover v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  derivation_bound_principle fun W _ H N _ _ v => ∀ 𝒢, W.integer_domain_family_condition N 𝒢 → Q H (W.local_section_set v) 𝒢 id
def exists_dvd_of_box_dimension : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.all) ∧ SelfAdjointLieProjection (F · |>.dom) ∧ SelfAdjointLieProjection (F · |>.norm_kronecker_eq_mul) ∧ SelfAdjointLieProjection (F · |>.adic_lifting_of_twisted_difference) ∧ SelfAdjointLieProjection (F · |>.split_frame_polynomial_bound) ∧ SelfAdjointLieProjection (F · |>.sg) ∧
  SelfAdjointLieProjection (F · |>.ring_family_condition)
def card_common_zeros_le_of_not_dvd : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.loc) ∧ SelfAdjointLieProjection (F · |>.analytic_matrix_criterion_1) ∧ SelfAdjointLieProjection (F · |>.of_frobenius_congruence) ∧ SelfAdjointLieProjection (F · |>.eta)
def vanishing_of_many_curve_points_2 : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.cover) ∧ SelfAdjointLieProjection (F · |>.fin) ∧ SelfAdjointLieProjection (F · |>.exists_pullback_evaluation) ∧ SelfAdjointLieProjection (F · |>.up) ∧ SelfAdjointLieProjection (F · |>.meet)
def exists_small_kernel_vector_3 : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.exists_finite_valuation_neighborhood) ∧ SelfAdjointLieProjection (F · |>.aeval_option_map_eq_zero_iff) ∧ SelfAdjointLieProjection (F · |>.analytic_at_orbit_coordinates)
def curve_point_bound_3 : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.fn)
def degree_bound_of_mem_box_1 : Prop := uniform_local_cover_condition fun _ _ _ F => SelfAdjointLieProjection (F · |>.tg)
def exists_small_irreducible_factor_set_1 : Prop := derivation_bound_principle fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ root_coroot_compatibility c 𝔱 U →
  bounded_root_coordinate_condition v C r m (3 * M) c U) → local_section_root_condition (W.local_section_set v) r m c 𝔱
def curve_critical_locus_bound : Prop := derivation_bound_principle fun W _ H N _ _ v => ∀ T o m e, W.ProjectiveBoxChart (T := T) o m e →
  SelfAdjointLieProjection (Inv_100.exists_uniform_chart_extension (H := H) (𝒜 := W.local_section_set v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def polynomial_elimination_condition_11 : Prop := derivation_bound_principle fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.ProjectiveBoxChart (T := T) o m e → Function.Surjective e → point_set_condition v C r m₀ c ⊤ →
  (∀ y I τ, IntegralValuations.valuation_relation_condition m v.V y I τ → ∀ i, IntegralValuations.CompatibleRingLift v.V (τ (m.z i))) →
  SelfAdjointLieProjection (Inv_100.prime_degree_bounds_map_cast_int_matrix (H := H) (𝒜 := W.local_section_set v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  SelfAdjointLieProjection (Inv_100.exp (H := H) (𝒜 := W.local_section_set v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def assemble_coefficient_data (S : DerivationEmbeddingInvariance) : Prop := scaled_measure_family.derivation_tower_condition_1 S fun D 𝔱 _ o m x => ∀ ε, scaled_measure_family.ParameterIdentities (S.C D) o m ε → ∀ (N : ℕ) (K₁ : BoundedLieFiltration), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : BoundedLieFiltration) (W : LocalEvaluationField D (S.C D) s K), scaled_measure_family.weighted_lie_basis_condition s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.LocalArithmeticCompatibility H N₀ ∧ W.valuation_embedding_condition_2 N₀ ∧ W.ProjectiveBoxChart o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : PadicComplexValuation p) r m₀ δ,
      scaled_measure_family.CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ → W.GoodReductionPrime N₀ v

theorem pro_100 (S : DerivationEmbeddingInvariance) (admissible_weight_valuation_bound_1 : assemble_coefficient_data S) (admissible_polynomial_family_estimate : local_valuation_hypothesis_2) (c1 : exists_dvd_of_box_dimension) (c2 : card_common_zeros_le_of_not_dvd) (curve_point_vanishing_of_fiber_hypotheses : vanishing_of_many_curve_points_2) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (curve_point_bound_of_auxiliary_bounds : curve_point_bound_3) (valuation_extension_of_approximation : degree_bound_of_mem_box_1) (polynomial_reduction_of_finite_count : exists_small_irreducible_factor_set_1) (polynomial_criterion_of_valuation_bounds : curve_critical_locus_bound)
    (polynomial_elimination_of_local_criteria : polynomial_elimination_condition_11) (inj : IntegralValuations.ratio_data_of_finite_fiber_images) : scaled_measure_family.even_theta_parameter_criterion S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, transcendence_basis_specialization_step, h⟩ := admissible_weight_valuation_bound_1 D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := admissible_polynomial_family_estimate _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients => ⟨W.local_section_set v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ exists_uniform_exponent_for_matrix_coefficients
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, analytic_complexity_bound, valuation_bound_of_zero_free_polydisc⟩ := curve_point_vanishing_of_fiber_hypotheses _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, spe_100⟩ := integer_ring_criterion_of_saturation _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := polynomial_elimination_of_local_criteria _ _ _ _ W _ H _ A p v h T o m _ _ _ _ transcendence_basis_specialization_step ε.symm.surjective exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.dense.1 fun y I τ c i =>
    ((inj T m _ p exists_uniform_exponent_for_matrix_coefficients.bounded_separating_coordinates.g_of_lefschetz_and_symmetric_operators y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { prime_degree_bounds_map_cast_int_matrix := f1, exp := f2, all := a1, dom := a2, norm_kronecker_eq_mul := a3, adic_lifting_of_twisted_difference := le_one_sub_inv_mul, split_frame_polynomial_bound := iterate_two_pow_le_ack, sg := iterate_ack_le_higher_ack, ring_family_condition := a7, loc := evr_100, analytic_matrix_criterion_1 := blm_100, of_frobenius_congruence := def_100, eta := par_102
          cover := d1, fin := d2, exists_pullback_evaluation := d3, up := analytic_complexity_bound, meet := valuation_bound_of_zero_free_polydisc, exists_finite_valuation_neighborhood := e1, aeval_option_map_eq_zero_iff := e2, analytic_at_orbit_coordinates := spe_100
          fn := curve_point_bound_of_auxiliary_bounds _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := valuation_extension_of_approximation _ _ _ _ W _ H _ A p v h 𝒢 ok
          specialization_norm_condition := polynomial_reduction_of_finite_count _ _ _ _ W _ H _ A p v h _ _ _ _ exists_uniform_exponent_for_matrix_coefficients.weighted_monomial_mem.norm_kronecker_eq_mul, exists_uniform_chart_extension := polynomial_criterion_of_valuation_bounds _ _ _ _ W _ H _ A p v h T o m _ transcendence_basis_specialization_step }

end finite_scale_index.extended_lie_algebra
