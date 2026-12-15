import P.OrderedRootData_M33554
import P.ValuationNormMeanHypotheses_M70465
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable Module IntermediateFieldIndependence_2
open scoped Classical

section
variable {k : Type} [Field k]

def ValuationOperatorBounds (N : ℕ) (y : k) (z : ℕ → k) : Prop := ∃ M ≤ N, ∃ q : Sea_100, encode q ≤ N ∧ (M + 1 : ℕ) * y = q.val (bound_of_adjoint_spectral_condition y⁻¹ z)

variable (r : ℕ) (x : ℕ → k)

def mat_100 (i : ℕ) : k := if i < 2 * r then x i else 0

def IndexedFunctionCompatibility : Prop := (∃ i < r, x (2 * i) ≠ 0) ∧ ∃ i < r, x (2 * i + 1) ≠ 0

def AlgebraicCoordinateData (m n N : ℕ) : Prop := ∃ f ≠ (0 : k), ∀ i < r, ∀ j ≤ 2 * r, ∀ l < r, x (2 * i) * bound_of_adjoint_spectral_condition 1 x j = 0 ∨
  ValuationOperatorBounds N (f * x (2 * l + 1) ^ (m * n + 1) / (x (2 * i) ^ (m * n) * bound_of_adjoint_spectral_condition 1 x j ^ n)) fun u =>
    if u % 2 = 0 then mat_100 r x u / x (2 * i) else bound_of_adjoint_spectral_condition 1 (mat_100 r x) (u / 2) / bound_of_adjoint_spectral_condition 1 x j

def coefficient_sequence_condition (n N : ℕ) (γ : ℕ → k) (τ : k) : Prop := ∃ f ≠ (0 : k), ∀ l < r, ∀ i < r, ∀ e ≤ 1, x (2 * l + 1) = 0 ∨
  ValuationOperatorBounds N (f * x (2 * i) ^ n * τ ^ e / x (2 * l + 1) ^ n) fun u =>
    if u % 2 = 0 then γ (u / 2) else mat_100 r x u / x (2 * l + 1)

end

def period_embedding_of_projective_criterion (L : Type) {Ω ι : Type} [Field L] [Field Ω] [Algebra L Ω] (τ : Ω) (a : ι → Ω) : ℝ :=
  mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L τ => Real.log (⨆ i, (b.1 (a i) : ℝ))

def Proj (E : List Sea_100) (r : ℕ) (x : ℕ → ℂ) : Prop := ∃ y : ℕ → ℂ, siegel_scale_estimate E fun i => if i < 2 * r then x i else y i

def search_family_condition_1 (E : List Sea_100) (r n N : ℕ) : Prop := ∃ (γ : ℕ → ℂ) (p : Sea_100), encode p ≤ N ∧
  (∃ τ, p.val (bound_of_adjoint_spectral_condition τ γ) ≠ 0) ∧ ∀ τ, p.val (bound_of_adjoint_spectral_condition τ γ) ≠ 0 → ∃ x, Proj E r x ∧ IndexedFunctionCompatibility r x ∧ coefficient_sequence_condition r x n N γ τ

def field_extension_element_predicate_principle (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (τ : Ω), TrivialPolynomialReduction L τ → p L Ω τ

structure ValuationBoundMonotonicity : Prop where
  mono {k : Type} [Field k] {N N' : ℕ} {y : k} {z} : N ≤ N' → ValuationOperatorBounds N y z → ValuationOperatorBounds N' y z
  map {k k' : Type} [Field k] [Field k'] (σ : k →+* k') {N : ℕ} {y : k} {z} : ValuationOperatorBounds N (σ y) (σ ∘ z) ↔ ValuationOperatorBounds N y z
  ex {k : Type} [Field k] [CharZero k] (y : k) (z : ℕ → k) : IsIntegral (Algebra.adjoin ℚ (Set.range z)) y ↔
    ∃ N, ValuationOperatorBounds N y z
  le {k : Type} [Field k] {N : ℕ} {y : k} {z} (v : AbsoluteValue k ℝ) : ValuationOperatorBounds N y z → (∀ u, v (z u) ≤ 1) →
    v (N + 1).factorial * v y ≤ (N + 2).factorial ∧ (IsNonarchimedean v → v (N + 1).factorial * v y ≤ 1)

def intermediate_field_absolute_bounds : Prop := ∀ (r m : ℕ) (x : ℕ → ℂ), IndexedFunctionCompatibility r x → (∃ n N, AlgebraicCoordinateData r x m n N) ∨ ¬field_extension_element_predicate_principle fun L Ω _ _ _ τ =>
  ∀ x' : ℕ → Ω, SamePowerClasses (mat_100 r x) x' → period_embedding_of_projective_criterion L τ (fun i : Fin r => x' (2 * i + 1)) ≤ period_embedding_of_projective_criterion L τ fun i : Fin r => x' (2 * i)

def absolute_value_restriction_condition : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ τ => ∀ (r : ℕ) (x : ℕ → Ω), IndexedFunctionCompatibility r x →
  period_embedding_of_projective_criterion L τ (fun i : Fin r => x (2 * i)) < period_embedding_of_projective_criterion L τ (fun i : Fin r => x (2 * i + 1)) →
    ∃ (n N : ℕ) (γ : ℕ → L), coefficient_sequence_condition r x n N (fun i => algebraMap L Ω (γ i)) τ

def absolute_value_restriction_condition_3 : Prop := field_extension_element_predicate_principle fun L Ω _ _ _ τ => ∀ (r n N : ℕ) (x : ℕ → Ω) (γ : ℕ → L), IndexedFunctionCompatibility r x →
  coefficient_sequence_condition r x n N (fun i => algebraMap L Ω (γ i)) τ →
    period_embedding_of_projective_criterion L τ (fun i : Fin r => x (2 * i)) < period_embedding_of_projective_criterion L τ fun i : Fin r => x (2 * i + 1)

def polynomial_identity_condition : Prop := ∀ (γ : ℕ → ℂ) (τ : ℂ), Transcendental (IntermediateField.adjoin ℚ (Set.range γ)) τ →
  ∃ L : Subfield ℂ, TrivialPolynomialReduction L τ ∧ ∀ i, γ i ∈ L

structure ComputableCoordinatePredicates : Prop where
  proj : uniform_padic_predicate fun (a : List Sea_100 × ℕ) x => Proj a.1 a.2 x
  reindex_coefficients : uniform_padic_predicate fun (r : ℕ) x => IndexedFunctionCompatibility r x
  pos : uniform_padic_predicate fun (a : ℕ × ℕ × ℕ × ℕ) x => AlgebraicCoordinateData a.1 x a.2.1 a.2.2.1 a.2.2.2
  neg : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) z => ∃ x, Proj a.1 a.2.1 x ∧ IndexedFunctionCompatibility a.2.1 x ∧
    coefficient_sequence_condition a.2.1 x a.2.2.1 a.2.2.2 (fun i => z (i + 1)) (z 0)
  primitive_recursive_bound_4 : uniform_padic_predicate fun (a : List Sea_100 × ℕ × ℕ × ℕ) _ => search_family_condition_1 a.1 a.2.1 a.2.2.1 a.2.2.2

def absolute_value_comparison_condition_13 : Prop := ∀ (E : List Sea_100) (r m : ℕ) (x : ℕ → ℂ), Proj E r x → IndexedFunctionCompatibility r x →
  ∃ n N, AlgebraicCoordinateData r x m n N ∨ search_family_condition_1 E r n N

def intermediate_field_norm_condition : Prop := ∃ W : ℕ → ℕ, SublatticeShiftAndTailConditions W ∧ ∀ (E : List Sea_100) (r m : ℕ), (∀ (L : Subfield ℂ) (τ : ℂ), TrivialPolynomialReduction L τ →
  ∀ x, Proj E r x → IndexedFunctionCompatibility r x → period_embedding_of_projective_criterion L τ (fun i : Fin r => x (2 * i + 1)) ≤ period_embedding_of_projective_criterion L τ fun i : Fin r => x (2 * i)) →
    ∀ x, Proj E r x → IndexedFunctionCompatibility r x → ∃ n, AlgebraicCoordinateData r x m n (W (encode E + r + m))

structure supported_on (V : Type) : Type 1 where
  k : Type
  [field : Field k]
  φ : V → k
  v : AbsoluteValue k ℝ

attribute [instance] supported_on.field

section
variable {P : Type} [Pol_100 P] (V : P → Type)

structure NaturalScalarFamilyCondition (φ : ∀ π (τ : supported_on (V π)), τ.k) : Prop where
  map : ∀ π (τ τ' : supported_on (V π)) (σ : τ.k →+* τ'.k), τ'.φ = σ ∘ τ.φ → φ π τ' = σ (φ π τ)
  homogeneous_term_weight : scalar_family_condition ((AnalyticLocalSection.exists_valuation_adapted_coordinates P).exists_exponential_counting_parameters V) fun π x => φ π ⟨ℂ, x.2, .trivial⟩

def supported_family_condition (I : P → Type) (φ : ∀ π (τ : supported_on (V π)), I π → τ.k) : Prop :=
  subgroup_growth_condition I ∧ NaturalScalarFamilyCondition (fun p : Σ π, I π => V p.1) fun p τ => φ p.1 τ p.2

def Mat_100 (f : ∀ π, supported_on (V π) → ℝ) : Prop := ∃ I J S T, supported_family_condition V I S ∧ supported_family_condition V J T ∧ ∀ π τ, T π τ ≠ 0 ∧
  f π τ = (⨆ i, τ.v (S π τ i)) / ⨆ j, τ.v (T π τ j)

def EvenFourPointInequality (f : ∀ π, supported_on (V π) → ℝ) : Prop := ∃ I J S T, ∃ n : P → ℕ, SublatticeShiftAndTailConditions n ∧ supported_family_condition V I S ∧ supported_family_condition V J T ∧ ∀ π τ,
  S π τ ≠ 0 ∧ T π τ ≠ 0 ∧ (n π + 1) * f π τ = Real.log (⨆ i, τ.v (S π τ i)) - Real.log (⨆ j, τ.v (T π τ j))

def complex_realization_condition {V κ : Type} (a : κ → V) (R : (V → ℂ) → Prop) : Prop := ∀ c, {y | R y ∧ y ∘ a = c}.Countable

end

def uniform_family_property {P : Type} [Pol_100 P] (J : P → Type) (p : ∀ (P' : Type) [Pol_100 P'] (ρ : P' → P), (∀ π, J (ρ π)) → Prop) :
    Prop := ∀ (P' : Type) [Pol_100 P'] (ρ : P' → P), SublatticeShiftAndTailConditions ρ → ∀ j, p P' ρ j

structure PolynomialPullbackAxioms : Prop where
  pull {P P' : Type} [Pol_100 P] [Pol_100 P'] {V : P → Type} {φ} {ρ : P' → P} : NaturalScalarFamilyCondition V φ → SublatticeShiftAndTailConditions ρ →
    NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π => φ (ρ π)
  atom {P : Type} [Pol_100 P] {V : P → Type} (a : ∀ π, V π) : NaturalScalarFamilyCondition V fun π τ => τ.φ (a π)
  nat {P : Type} [Pol_100 P] {V : P → Type} {n : P → ℕ} : SublatticeShiftAndTailConditions n → NaturalScalarFamilyCondition V fun π _ => n π
  zero {P : Type} [Pol_100 P] {V : P → Type} : NaturalScalarFamilyCondition V fun _ _ => 0
  one {P : Type} [Pol_100 P] {V : P → Type} : NaturalScalarFamilyCondition V fun _ _ => 1
  add {P : Type} [Pol_100 P] {V : P → Type} {f g} : NaturalScalarFamilyCondition V f → NaturalScalarFamilyCondition V g → NaturalScalarFamilyCondition V fun π τ => f π τ + g π τ
  sub {P : Type} [Pol_100 P] {V : P → Type} {f g} : NaturalScalarFamilyCondition V f → NaturalScalarFamilyCondition V g → NaturalScalarFamilyCondition V fun π τ => f π τ - g π τ
  mul {P : Type} [Pol_100 P] {V : P → Type} {f g} : NaturalScalarFamilyCondition V f → NaturalScalarFamilyCondition V g → NaturalScalarFamilyCondition V fun π τ => f π τ * g π τ
  div {P : Type} [Pol_100 P] {V : P → Type} {f g} : NaturalScalarFamilyCondition V f → NaturalScalarFamilyCondition V g → NaturalScalarFamilyCondition V fun π τ => f π τ / g π τ
  pow {P : Type} [Pol_100 P] {V : P → Type} {f} {n : P → ℕ} : NaturalScalarFamilyCondition V f → SublatticeShiftAndTailConditions n → NaturalScalarFamilyCondition V fun π τ => f π τ ^ n π
  cases {P : Type} [Pol_100 P] {V : P → Type} {f : ∀ π (τ : supported_on (V π)), τ.k} (p : P → Prop) :
    (NaturalScalarFamilyCondition (fun π : {π // p π} => V π.1) fun π => f π.1) → (NaturalScalarFamilyCondition (fun π : {π // ¬p π} => V π.1) fun π => f π.1) → NaturalScalarFamilyCondition V f
  elim {P : Type} [Pol_100 P] {V I J : P → Type} {f : ∀ π (τ : supported_on (V π)), I π ⊕ J π → τ.k} (j : ∀ π, I π ⊕ J π) :
    (uniform_family_property I fun _ _ ρ i => NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (uniform_family_property J fun _ _ ρ i => NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → NaturalScalarFamilyCondition V fun π τ => f π τ (j π)
  ite {P : Type} [Pol_100 P] {V I : P → Type} {S f g} : supported_family_condition V I S → NaturalScalarFamilyCondition V f → NaturalScalarFamilyCondition V g →
    NaturalScalarFamilyCondition V fun π τ => if S π τ = 0 then f π τ else g π τ
  prod {P : Type} [Pol_100 P] {V I : P → Type} [∀ π, Fintype (I π)] {S} : supported_family_condition V I S → NaturalScalarFamilyCondition V fun π τ => ∏ i, S π τ i
  det {P : Type} [Pol_100 P] {V : P → Type} {n : P → ℕ} {M : ∀ π (τ : supported_on (V π)), Matrix (Fin (n π)) (Fin (n π)) τ.k} :
    SublatticeShiftAndTailConditions n → (uniform_family_property (fun π => Fin (n π) × Fin (n π)) fun _ _ ρ j =>
      NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π τ => M (ρ π) τ (j π).1 (j π).2) → NaturalScalarFamilyCondition V fun π τ => (M π τ).det

structure RationalSpanRules : Prop where
  pull {P P' : Type} [Pol_100 P] [Pol_100 P'] {V : P → Type} {f} {ρ : P' → P} : Mat_100 V f → SublatticeShiftAndTailConditions ρ →
    Mat_100 (fun π => V (ρ π)) fun π => f (ρ π)
  atom {P : Type} [Pol_100 P] {V : P → Type} {f} : NaturalScalarFamilyCondition V f → Mat_100 V fun π τ => τ.v (f π τ)
  zero {P : Type} [Pol_100 P] {V : P → Type} : Mat_100 V fun _ _ => 0
  one {P : Type} [Pol_100 P] {V : P → Type} : Mat_100 V fun _ _ => 1
  mul {P : Type} [Pol_100 P] {V : P → Type} {f g} : Mat_100 V f → Mat_100 V g → Mat_100 V fun π τ => f π τ * g π τ
  inv {P : Type} [Pol_100 P] {V : P → Type} {f} : Mat_100 V f → Mat_100 V fun π τ => (f π τ)⁻¹
  pow {P : Type} [Pol_100 P] {V : P → Type} {f} {n : P → ℕ} : Mat_100 V f → SublatticeShiftAndTailConditions n → Mat_100 V fun π τ => f π τ ^ n π
  max {P : Type} [Pol_100 P] {V : P → Type} {f g} : Mat_100 V f → Mat_100 V g → Mat_100 V fun π τ => max (f π τ) (g π τ)
  elim {P : Type} [Pol_100 P] {V I J : P → Type} {f : ∀ π, supported_on (V π) → I π ⊕ J π → ℝ} (j : ∀ π, I π ⊕ J π) :
    (uniform_family_property I fun _ _ ρ i => Mat_100 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inl (i π))) →
    (uniform_family_property J fun _ _ ρ i => Mat_100 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (.inr (i π))) → Mat_100 V fun π τ => f π τ (j π)
  many {P : Type} [Pol_100 P] {V I : P → Type} {f : ∀ π, supported_on (V π) → I π → ℝ} : subgroup_growth_condition I →
    (uniform_family_property I fun _ _ ρ i => Mat_100 (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → (Mat_100 V fun π τ => ⨆ i, f π τ i) ∧
      (Mat_100 V fun π τ => ⨅ i, f π τ i) ∧ ∀ s : ∀ π, Finset (I π), Mat_100 V fun π τ => ∏ i ∈ s π, f π τ i

structure PolynomialBoundPullback : Prop where
  pull {P P' : Type} [Pol_100 P] [Pol_100 P'] {V : P → Type} {f} {ρ : P' → P} : EvenFourPointInequality V f → SublatticeShiftAndTailConditions ρ →
    EvenFourPointInequality (fun π => V (ρ π)) fun π => f (ρ π)
  log {P : Type} [Pol_100 P] {V : P → Type} {f} : Mat_100 V f → EvenFourPointInequality V fun π τ => Real.log (f π τ)
  zero {P : Type} [Pol_100 P] {V : P → Type} : EvenFourPointInequality V fun _ _ => 0
  add {P : Type} [Pol_100 P] {V : P → Type} {f g} : EvenFourPointInequality V f → EvenFourPointInequality V g → EvenFourPointInequality V fun π τ => f π τ + g π τ
  sub {P : Type} [Pol_100 P] {V : P → Type} {f g} : EvenFourPointInequality V f → EvenFourPointInequality V g → EvenFourPointInequality V fun π τ => f π τ - g π τ
  neg {P : Type} [Pol_100 P] {V : P → Type} {f} : EvenFourPointInequality V f → EvenFourPointInequality V fun π τ => -f π τ
  smul {P : Type} [Pol_100 P] {V : P → Type} {f} {c : P → ℝ} (n : P → ℕ) : EvenFourPointInequality V f → SublatticeShiftAndTailConditions c → SublatticeShiftAndTailConditions n →
    (∀ π, n π ≠ 0 ∧ ∃ a : ℤ, n π * c π = a) → EvenFourPointInequality V fun π τ => c π * f π τ
  max {P : Type} [Pol_100 P] {V : P → Type} {f g} : EvenFourPointInequality V f → EvenFourPointInequality V g → EvenFourPointInequality V fun π τ => max (f π τ) (g π τ)
  min {P : Type} [Pol_100 P] {V : P → Type} {f g} : EvenFourPointInequality V f → EvenFourPointInequality V g → EvenFourPointInequality V fun π τ => min (f π τ) (g π τ)
  inf {P : Type} [Pol_100 P] {V I : P → Type} {f : ∀ π, supported_on (V π) → I π → ℝ} : subgroup_growth_condition I →
    (uniform_family_property I fun _ _ ρ i => EvenFourPointInequality (fun π => V (ρ π)) fun π τ => f (ρ π) τ (i π)) → EvenFourPointInequality V fun π τ => ⨅ i, f π τ i

def absolute_value_family_condition : Prop := GrowthDualityHypotheses → SearchEncodingBounds → ValuationBoundMonotonicity
def extension_bound_condition_1 : Prop := Bou_101 → ValuationNormMeanHypotheses → ValuationBoundMonotonicity → absolute_value_restriction_condition
def intermediate_field_place_condition_1 : Prop := Bou_101 → ValuationNormMeanHypotheses → ValuationBoundMonotonicity → absolute_value_restriction_condition_3
def auxiliary_core_condition : Prop := polynomial_identity_condition
def absolute_value_extension_condition_26 : Prop := GrowthDualityHypotheses → vanishing_relation_or_matrix_point_bound → ComputableCoordinatePredicates
def intermediate_field_absolute_value_condition : Prop := GrowthDualityHypotheses → PowerClassTransfer → discriminant_error_bound → ValuationBoundMonotonicity → intermediate_field_absolute_bounds → absolute_value_restriction_condition → ComputableCoordinatePredicates → absolute_value_comparison_condition_13
def absolute_value_compatibility_5 : Prop := GrowthDualityHypotheses → PowerClassTransfer → SearchEncodingBounds → vanishing_relation_or_matrix_point_bound → polynomial_degree_condition → ValuationBoundMonotonicity → absolute_value_restriction_condition_3 → polynomial_identity_condition → ComputableCoordinatePredicates →
  absolute_value_comparison_condition_13 → intermediate_field_norm_condition
def intermediate_abs_bound : Prop := PredicateClosureAxioms → AnalyticGraphCriterion → PolynomialPullbackAxioms
def intermediate_abs_comparison : Prop := PolynomialPullbackAxioms → RationalSpanRules
def intermediate_abs_condition : Prop := PolynomialPullbackAxioms → RationalSpanRules → PolynomialBoundPullback

end w_arith.EffectiveForm_1
