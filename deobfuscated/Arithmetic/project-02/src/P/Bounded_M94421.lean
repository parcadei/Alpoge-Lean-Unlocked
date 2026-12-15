import P.UniformEndpointHypotheses_M64048

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter Height KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

theorem bound_index : WittHomogeneityHypotheses := CyclicInvariantDivisor.bound_index witt_homogeneous_certificate.model_lifting_principles_1 SmoothCurve_1.core_data_of_valuation_growth

section
variable {K L : Type} [Field K] [Field L] [Algebra K L] {n₁ n₂ n₃ n₄ : ℕ}

abbrev cartier_image_condition (U : ValuationSubring L) : Prop := ∀ q : ℚ, (q : L) ∈ U

def Le (b : Set L) (k k' : ℕ) (l : L) (A : Fin n₁ → L) (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) : Prop :=
  ∃ j i', ∀ i j', ∃ G ∈ b, l * (A i ^ k' * B' j' ^ k) = G * (B j ^ k' * A' i' ^ k)

def max_valuation_eq_pow_mul_max_valuation (U : ValuationSubring L) (k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) (γ : L) : Prop := γ ≠ 0 ∧ ∃ i j,
  (∀ i', U.valuation (A i') ≤ U.valuation (A i)) ∧ (∀ j', U.valuation (B j') ≤ U.valuation (B j)) ∧
    U.valuation (A i) = U.valuation γ ^ k * U.valuation (B j)

def LocalPolynomialReduction (O : ValuationSubring L) (A : Fin n₁ → L) (a : Fin n₁ → K) : Prop :=
  a ≠ 0 ∧ ∃ μ, ∀ i, O.valuation (μ * A i - algebraMap K L (a i)) < 1

def SquareCornerBounds {X : Scheme.{0}} [IsIntegral X] (q : Spec (.of L) ⟶ X) (U : ValuationSubring L) (y : X) : Prop :=
  combine_projector_height_bounds q ⤳ y ∧ ∀ f ∈ localRing_1 y, ∃ z ∈ U, has_rational_function_value q f z

structure RelativeDifferentialPointData (Φ : MarkedFamilyRationalFunctions) (d : Derivation K L L) : Type where
  q : Spec (.of L) ⟶ Φ.X
  p : Spec (.of K) ⟶ Φ.X
  A : Fin Φ.ν → L
  B : Fin Φ.ν' → L
  base : q ≫ Φ.π = spec (algebraMap K L) ≫ p ≫ Φ.π
  smooth : Φ.admissible_place (combine_projector_height_bounds q)
  off : combine_projector_height_bounds q ∉ Set.range Φ.z
  a_ne_zero_1 : A ≠ 0
  ideal_finset_identity : B ≠ 0
  cross : ∀ (u f g : Φ.K) f' a b i j, D (Base Φ.π) Φ.K f = g • Φ.θ → has_rational_function_value q f f' → has_rational_function_value q (u * Φ.s i) a →
    has_rational_function_value q (u * g ^ Φ.k * Φ.r j) b → A i * b = d f' ^ Φ.k * a * B j

variable {Φ Φ' : MarkedFamilyRationalFunctions} {d : Derivation K L L} (S : RelativeDifferentialPointData Φ d)

abbrev RelativeDifferentialPointData.Pol_100 (U : ValuationSubring L) (γ : L) : Prop := max_valuation_eq_pow_mul_max_valuation U Φ.k S.A S.B γ

abbrev RelativeDifferentialPointData.Le (S' : RelativeDifferentialPointData Φ' d) (b : Set L) : Prop := separates_subsets.Le b Φ.k Φ'.k 1 S.A S.B S'.A S'.B

def RelativeDifferentialPointData.polynomial_system_point_condition (γ : Φ.X → L) : Prop := ∀ y, combine_projector_height_bounds S.q ⤳ y → γ y ≠ 0 ∧
  (∀ z, combine_projector_height_bounds S.q ⤳ z → has_rational_function_value S.q (Φ.log_abs_eq_neg_weight_mul_ord y / Φ.log_abs_eq_neg_weight_mul_ord z) (γ y / γ z)) ∧ (∀ f e f' e', Φ.ApproximateInvariantBounds (Φ.log_abs_eq_neg_weight_mul_ord y) f e →
    has_rational_function_value S.q f f' → has_rational_function_value S.q e e' → d f' ^ Φ.k = (e' * γ y) ^ Φ.k) ∧ ∃ T : Finset Φ.K, (∀ f ∈ T, f ∈ localRing_1 y) ∧
      ∀ U, (∀ f ∈ T, ∃ z ∈ U, has_rational_function_value S.q f z) → S.Pol_100 U (γ y)

def place_weight_condition_1 (Φ : MarkedFamilyRationalFunctions) (p : Spec (.of K) ⟶ Φ.X) (w : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (σ : E →+* K) (a : Fin Φ.ν → E) (b : Fin Φ.ν' → E), rational_functions_take_values p Φ.s (σ ∘ a) ∧ rational_functions_take_values p Φ.r (σ ∘ b) ∧
    w = (logHeight a - logHeight b) / (Φ.k * finrank ℚ E)

end

def relative_differential_point_principle (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L},
    RelativeDifferentialPointData Φ d → Prop) : Prop := ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (Φ : MarkedFamilyRationalFunctions)
  (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d), P S

def product_ring_map_principle (P : ∀ (_ : Ultrafilter ℕ) {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
    [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω], ((∀ k, E k) →+* K) →
    ((∀ k, L k) →+* Ω) → Prop) : Prop :=
  ∀ (𝒰 : Ultrafilter ℕ) (E L : ℕ → Type) [∀ k, Field (E k)] [∀ k, Field (L k)] [∀ k, Algebra (E k) (L k)] (K Ω : Type)
    [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (e : (∀ k, E k) →+* K) (ℓ : (∀ k, L k) →+* Ω), ultrafilter_map_condition 𝒰 e →
    ultrafilter_map_condition 𝒰 ℓ → (∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k)) → P 𝒰 e ℓ

def UniformBasisBound : Prop := ∀ (L : Type) [Field L] (U : ValuationSubring L) (n₁ n₂ k : ℕ) (A : Fin n₁ → L) (B : Fin n₂ → L) γ,
  0 < k → B ≠ 0 → max_valuation_eq_pow_mul_max_valuation U k A B γ → (∀ γ', max_valuation_eq_pow_mul_max_valuation U k A B γ' → U.valuation γ = U.valuation γ') ∧
    ∀ (n₃ n₄ k' : ℕ) (A' : Fin n₃ → L) (B' : Fin n₄ → L) γ', 0 < k' → B' ≠ 0 → max_valuation_eq_pow_mul_max_valuation U k' A' B' γ' →
      (Le U k k' 1 A B A' B' ↔ U.valuation γ ≤ U.valuation γ')

def number_field_zeta_condition : Prop := ∀ (k k' : ℕ) (N : ℕ+), 0 < k → 0 < k' → ∃ c : ℝ, ∀ (K E E' : Type) [Field K] [CharZero K]
  [Algebra.IsAlgebraic ℚ K] [Field E] [NumberField E] [Field E'] [NumberField E'] (σ : E →+* K) (σ' : E' →+* K)
  (n₁ n₂ n₃ n₄ : ℕ) (a : Fin n₁ → E) (b : Fin n₂ → E) (a' : Fin n₃ → E') (b' : Fin n₄ → E') (l : K), a ≠ 0 → b ≠ 0 →
  a' ≠ 0 → b' ≠ 0 → l ≠ 0 → (∀ β, InvariantBoundaryPotential β → Le (β N) k k' l (σ ∘ a) (σ ∘ b) (σ' ∘ a') (σ' ∘ b')) →
    (logHeight a - logHeight b) / (k * finrank ℚ E) ≤ (logHeight a' - logHeight b') / (k' * finrank ℚ E') + c

def local_derivation_defect_bounds : Prop := ∀ (K L : Type) [Field K] [Field L] [Algebra K L] (n₁ n₂ n₃ n₄ k k' : ℕ) (N : ℕ+) (A : Fin n₁ → L)
  (B : Fin n₂ → L) (A' : Fin n₃ → L) (B' : Fin n₄ → L) (a b a' b' : _ → K), ∀ O ∈ exists_finsupp_finite_place_exponents K L, LocalPolynomialReduction O A a →
  LocalPolynomialReduction O B b → LocalPolynomialReduction O A' a' → LocalPolynomialReduction O B' b' → Le O k k' 1 A B A' B' → Le O k' k 1 A' B' A B →
  (∀ β, InvariantBoundaryPotential β → Le (β N) k k' 1 A B A' B') → ∃ l ≠ 0, ∀ β, InvariantBoundaryPotential β → Le (β N) k k' l a b a' b'

def number_field_place_condition_1 : Prop := valuation_subring_predicate_condition_1 fun {K} L _ _ _ W => ∀ (U : ValuationSubring L) (s : Finset L) (F : L), UniformSectionFrameBounds W U →
  (∀ x ∈ s, x ∈ U) → (∃ x ∈ s, Transcendental K x) → (∀ O, Over K O → (∀ x ∈ s, x ∈ O) → F ∈ O) →
  (∀ V : ValuationExtensionWithFrame L W, (∀ x ∈ s, x ∈ V.V) → ∀ x ∈ s, TranslatedFrame K V.V x → F ∈ V.V) → F ∈ U

def valuation_tuple_compatibility : Prop := relative_differential_point_principle fun {K L} _ _ _ {Φ _} S => ∀ W : ValuationSubring K, cartier_image_condition W → ∃ τ : Φ.T,
  ∀ U : ValuationSubring L, (∀ a ∈ W, algebraMap K L a ∈ U) → ∃ y, SquareCornerBounds S.q U y ∧ Φ.π y ⤳ τ ∧ (UniformSectionFrameBounds W U → Φ.π y = τ)

def GeneralPosition_1 : Prop := relative_differential_point_principle fun S => ∃ γ, S.polynomial_system_point_condition γ

def arithmetic_growth_condition : Prop := relative_differential_point_principle fun {K L} _ _ _ {_ _} S => ∀ (W : ValuationSubring K) (U : ValuationSubring L), cartier_image_condition W →
  UniformSectionFrameBounds W U → ∃ j > 0, ∃ η γ, S.Pol_100 U γ ∧ U.valuation η = U.valuation γ ^ j ∧ ∀ U' : ValuationSubring L,
    (∀ a ∈ W, algebraMap K L a ∈ U') → ∃ γ', S.Pol_100 U' γ' ∧ U'.valuation η ≤ U'.valuation γ' ^ j

def Log_1 : Prop := relative_differential_point_principle fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, cartier_image_condition U →
  ∃ γ v, S.Pol_100 U γ ∧ U.valuation γ ≤ U.valuation (d v / v)

def valuation_coefficient_bound : Prop := relative_differential_point_principle fun {_ L} _ _ _ {_ d} S => ∀ U : ValuationSubring L, cartier_image_condition U → ∃ (s : Finset L) (γ : L),
  (∀ x ∈ s, x ∈ U) ∧ (∃ x ∈ s, d x ≠ 0) ∧ ∀ U' : ValuationSubring L, cartier_image_condition U' → (∀ x ∈ s, x ∈ U') →
    S.Pol_100 U' γ ∧ ∀ x ∈ s, U'.valuation (d x) ≤ U'.valuation γ

def submodule_growth_condition : Prop := field_extension_predicate_condition fun K L _ _ _ => ∀ (Φ Φ' : MarkedFamilyRationalFunctions) (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (S' : RelativeDifferentialPointData Φ' d),
  (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ U : ValuationSubring L, cartier_image_condition U → S.Le S' U

def local_valuation_condition_49 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (E : ℕ → Type) [∀ k, Field (E k)] (K : Type) [Field K]
  (e : (∀ k, E k) →+* K), ultrafilter_map_condition 𝒰 e → (∀ k, IsAlgClosed (E k)) → IsAlgClosed K

def ultraproduct_derivation_extension : Prop := product_ring_map_principle fun _ {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ d : ∀ k, Derivation (E k) (L k) (L k),
  ∃ δ : Derivation K Ω Ω, ∀ w, δ (ℓ w) = ℓ fun k => d k (w k)

def finite_place_hypothesis_1 : Prop := product_ring_map_principle fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => ∀ (Φ : MarkedFamilyRationalFunctions)
  (d : ∀ k, Derivation (E k) (L k) (L k)) (δ : Derivation K Ω Ω) (S : ∀ k, RelativeDifferentialPointData Φ (d k)),
  (∀ w, δ (ℓ w) = ℓ fun k => d k (w k)) → ∃ S' : RelativeDifferentialPointData Φ δ, ultrafilter_point_condition 𝒰 ℓ (fun k => (S k).q) S'.q ∧
    (∀ i, S'.A i = ℓ fun k => (S k).A i) ∧ ∀ j, S'.B j = ℓ fun k => (S k).B j

def SubspaceDegree : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (y : Φ.X), Φ.admissible_place y → ∃ (O : Φ.X.Opens) (u : Φ.K) (N : ℕ), y ∈ O ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d), combine_projector_height_bounds S.q ∈ O →
    ∃ x, has_rational_function_value S.q u x ∧ d x ≠ 0 ∧ (adjoin K (specialization_at_marked_point S.q) = ⊤ → FiniteDimensional K⟮x⟯ L ∧ finrank K⟮x⟯ L ≤ N) ∧
      ∃ s : Finset L, specialization_at_marked_point S.q ⊆ adjoin K (s : Set L) ∧ ∀ z ∈ s, IsAlgebraic K⟮x⟯ z

def local_arithmetic_condition : Prop := ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] (δ : Derivation K Ω Ω) (x : Ω),
  δ x ≠ 0 → Transcendental K x ∧ ∀ s : Finset Ω, (∀ z ∈ s, IsAlgebraic K⟮x⟯ z) → ∃ (L : IntermediateField K Ω)
    (d : Derivation K L L), has_bounded_polynomial_representation.V.Mie_100 K L ∧ (s : Set Ω) ⊆ L ∧ ∀ z : L, δ z = δ x * d z

def polynomial_relation_condition_1 : Prop := relative_differential_point_principle fun {K Ω} _ _ _ {Φ δ} S => ∀ (L : IntermediateField K Ω) (d : Derivation K L L) (μ : Ω),
  specialization_at_marked_point S.q ⊆ L → (∀ z : L, δ z = μ * d z) → ∃ (S' : RelativeDifferentialPointData Φ d) (ν : Ω), ν ≠ 0 ∧
    (∀ i, S.A i = μ ^ Φ.k * ν * S'.A i) ∧ ∀ j, S.B j = ν * S'.B j

def arithmetic_valuation_condition_11 : Prop := product_ring_map_principle fun 𝒰 {E L} _ _ _ {K Ω} _ _ _ _ ℓ => (∀ k, IsAlgClosed (E k)) → IsAlgClosed K →
  ∀ M : IntermediateField K Ω, has_bounded_polynomial_representation.V.Mie_100 K M → ∀ O : ValuationSubring M, Over K O → ∃ P : ∀ k, ValuationSubring (L k),
    (∀ k, Over (E k) (P k)) ∧ ∀ (z : M) w, z = ℓ w → (∀ᶠ k in 𝒰, w k ∈ P k) → z ∈ O

def Bounded_1 : Prop := ∀ Φ Φ' : MarkedFamilyRationalFunctions, ∃ N : ℕ+, ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L]
  [Algebra K L] (d : Derivation K L L) (S : RelativeDifferentialPointData Φ d) (S' : RelativeDifferentialPointData Φ' d), adjoin K (specialization_at_marked_point S.q) = ⊤ →
  adjoin K (specialization_at_marked_point S'.q) = ⊤ → (∀ O : ValuationSubring L, Over K O → S.Le S' O) → ∀ β, InvariantBoundaryPotential β → S.Le S' (β N)

def InvariantPairHypotheses : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (m : ℕ) (F K : Type) [Field F] [NumberField F] [Field K] [IsAlgClosed K]
  [Algebra F K] [Algebra.IsAlgebraic F K] (P : Pair F) (w : ℝ) (C : SmoothCurve_1 K) (p : C.X ⟶ P.C.X) (x : C.FieldValuedPoint),
  Φ.pair_weight_condition Φ.s Φ.r Φ.k m P w → is_curve_cover p → p x.exists_balanced_affine_rescaling = P.x.exists_balanced_affine_rescaling → ∃ (t : _) (i : C.X ⟶ Φ.X),
    IsPullback i C.hom Φ.π t ∧ i ⁻¹' Set.range Φ.z = p ⁻¹' P.Δ ∧ place_weight_condition_1 Φ (x.1 ≫ i) w

def number_field_valuation_condition_198 : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (K : Type) [Field K] [CharZero K] (φ : Φ.DifferentialMatrixModel K) (x : φ.C.FieldValuedPoint)
  (d : Derivation K φ.C.field φ.C.field), d ≠ 0 → φ.i x.exists_balanced_affine_rescaling ∉ Set.range Φ.z → ∃ S : RelativeDifferentialPointData Φ d, S.q = φ.q ∧
    ∀ (z : φ.C.X) (O : ValuationSubring φ.C.field), O.toSubring = localRing_1 z → ∃ κ, ∃ a ∈ O, S.Pol_100 O (κ / a) ∧
      (∀ f ∈ O, O.valuation (d f) ≤ O.valuation κ) ∧ (∃ f ∈ O, O.valuation (d f) = O.valuation κ) ∧
      (O.valuation a < 1 → O.valuation (d a) = O.valuation κ) ∧ (O.valuation a < 1 ↔ φ.i z ∈ Set.range Φ.z)

def number_field_valuation_condition_3 : Prop := ∀ (Φ : MarkedFamilyRationalFunctions) (K : Type) [Field K] [CharZero K] (φ : Φ.DifferentialMatrixModel K) (x : φ.C.FieldValuedPoint)
  (d : Derivation K φ.C.field φ.C.field) (S : RelativeDifferentialPointData Φ d) (O : ValuationSubring φ.C.field) a b, S.q = φ.q →
  O.toSubring = localRing_1 x.exists_balanced_affine_rescaling → rational_functions_take_values (x.1 ≫ φ.i) Φ.s a → rational_functions_take_values (x.1 ≫ φ.i) Φ.r b →
    LocalPolynomialReduction O S.A a ∧ LocalPolynomialReduction O S.B b

def Moc_101 : Prop := SmoothCurve_1.sharp_mordell_height_condition

structure ValuationPrerequisites : Prop extends ArithmeticDescentHypotheses

structure UniformBasisHypotheses : Prop extends ValuationPrerequisites where
  uniform_basis_bound_1 : separates_subsets.UniformBasisBound

structure ZetaHypotheses : Prop extends UniformBasisHypotheses where
  number_field_zeta_condition_1 : separates_subsets.number_field_zeta_condition

structure SubmoduleExponentHypotheses : Prop extends ZetaHypotheses where
  submodule_exponential_condition : separates_subsets.local_derivation_defect_bounds

structure FiniteValuationHypotheses : Prop extends SubmoduleExponentHypotheses where
  finite_valuation_condition_28 : separates_subsets.number_field_place_condition_1

structure CompatibleValuationTuples : Prop extends FiniteValuationHypotheses where
  valuation_tuple_compatibility_1 : separates_subsets.valuation_tuple_compatibility

structure GeneralPositionHypotheses : Prop extends CompatibleValuationTuples where
  general_position : separates_subsets.GeneralPosition_1

structure FiniteNumberFieldData : Prop extends GeneralPositionHypotheses where
  finite_number_field_condition_5 : separates_subsets.arithmetic_growth_condition

structure LogarithmicValuationHypotheses : Prop extends FiniteNumberFieldData where
  power_series_of_small_linear_coeffs : separates_subsets.Log_1

structure ValuativeSpanBounds : Prop extends LogarithmicValuationHypotheses where
  arithmetic_polynomial_condition_38 : separates_subsets.valuation_coefficient_bound

structure PolynomialAbsoluteValueHypotheses : Prop extends ValuativeSpanBounds where
  polynomial_data_9 : separates_subsets.submodule_growth_condition

structure ValuedFieldHypotheses : Prop extends PolynomialAbsoluteValueHypotheses where
  point_field_condition : separates_subsets.local_valuation_condition_49

structure NumberFieldValuationConditions : Prop extends ValuedFieldHypotheses where
  point_valuation_condition : separates_subsets.ultraproduct_derivation_extension

structure ExtendedValuationHypotheses : Prop extends NumberFieldValuationConditions where
  number_field_valuation_condition_69 : separates_subsets.finite_place_hypothesis_1

structure SubspaceDegreeHypotheses : Prop extends ExtendedValuationHypotheses where
  subspace_degree : separates_subsets.SubspaceDegree

structure FiniteIntermediateFieldHypotheses : Prop extends SubspaceDegreeHypotheses where
  finite_subfield_condition : separates_subsets.local_arithmetic_condition

structure ValuedPolynomialHypotheses : Prop extends FiniteIntermediateFieldHypotheses where
  polynomial_data_10 : separates_subsets.polynomial_relation_condition_1

structure IntermediateFieldSpanBounds : Prop extends ValuedPolynomialHypotheses where
  intermediate_valuation_condition_53 : separates_subsets.arithmetic_valuation_condition_11

structure BoundedAbsoluteValueData : Prop extends IntermediateFieldSpanBounds where
  bounded_data_1 : separates_subsets.Bounded_1

structure ContinuousMeasureHypotheses : Prop extends BoundedAbsoluteValueData where
  measure_data : separates_subsets.InvariantPairHypotheses

structure FieldValuationCompatibility : Prop extends ContinuousMeasureHypotheses where
  valued_field_condition_19 : separates_subsets.number_field_valuation_condition_198

structure HomogeneousSpanBounds : Prop extends FieldValuationCompatibility where
  field_valuation_compatibility_1 : separates_subsets.number_field_valuation_condition_3

end w_arith.UniformTestBounds.separates_subsets
