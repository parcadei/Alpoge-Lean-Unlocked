import P.IsIntegralOfPrimeLocalTests_M61483
import P.SumSqNormInnerMatrixMulVecEq_M26794
import P.HomogeneousVanishingBound_M21158
import P.Frames_M49248

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter Module IntermediateFieldIndependence_2 IntermediateField DynamicalSetting_1
open scoped NNReal Classical Pointwise

set_option linter.unusedVariables false

def weighted_matrix_condition (p : ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (_ : k → ℝ) (_ : Matrix (Fin r) J k), (J → ℝ) → Prop) :
    Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) (ω : J → ℝ),
  IsNonarchimedean v → (∀ j, ∃ c, ω j = v c) → p k J r v A ω

def ObservableFiltrationHypotheses : Prop := ∀ (k J : Type) [Field k] [Fintype J] (r : ℕ) (A : Matrix (Fin r) J k),
  (LinearIndependent k A ↔ ∃ σ : Fin r → J, (A.submatrix id σ).det ≠ 0) ∧
  ∀ (v : AbsoluteValue k ℝ) (ω : J → ℝ), (∀ j, 0 ≤ ω j) →
    (∀ g : Matrix (Fin r) (Fin r) k, valuation_constant v (g * A) ω = v g.det * valuation_constant v A ω) ∧
    (∀ σ : Fin r → J, v (A.submatrix id σ).det * ∏ j, ω (σ j) ≤ valuation_constant v A ω) ∧ 1 ≤ valuation_scale v A ω ∧
    ((∃ σ : Fin r → J, valuation_constant v A ω = v (A.submatrix id σ).det * ∏ j, ω (σ j)) ∨ valuation_constant v A ω = 0) ∧
    (LinearIndependent k A → (∀ j, 0 < ω j) → 0 < valuation_constant v A ω)

def square_corner_absolute_value_condition : Prop := weighted_matrix_condition fun k J _ _ r v A ω => (0 < valuation_constant v A ω → ∀ a,
  (⨆ i, v (a i)) ≤ valuation_scale v A ω * isi_100 v A ω a ∧ isi_100 v A ω a ≤ valuation_scale v A ω * ⨆ i, v (a i)) ∧
  ((∀ a, isi_100 v A ω a = ⨆ i, v (a i)) → valuation_constant v A ω = 1 ∧ valuation_scale v A ω = 1)

def weighted_matrix_valuation_duality : Prop := weighted_matrix_condition fun k J _ _ r v A ω => (∃ c, valuation_constant v A ω = v c) ∧ (0 < valuation_constant v A ω → ∀ p (t : ℝ), 0 ≤ t →
  ((∀ a, isi_100 v A ω a ≤ 1 → v (∑ i, a i * p i) ≤ t) ↔ exists_finite_valuation_neighborhood v A ω p ≤ t))

def Span : Prop := weighted_matrix_condition fun k J _ _ r v A _ => 0 < valuation_constant v A 1 → ∀ y, (∃ c : J → k, (∀ j, v (c j) ≤ 1) ∧
  y = A.mulVec c) ↔ ∀ (σ : Fin r → J) i, v ((A.submatrix id σ).updateCol i y).det ≤ valuation_constant v A 1

section

variable {K : Type} [Field K] (A : Subfield K)

structure ParametricPolynomialLaws : Prop where
  congr : ∀ f g, NaturalScalarFamilyCondition A f → (∀ᶠ τ in gen K, f τ = g τ) → NaturalScalarFamilyCondition A g
  atom : ∀ a ∈ A, NaturalScalarFamilyCondition A fun τ => τ.φ a
  nat : ∀ n : ℕ, NaturalScalarFamilyCondition A fun _ => n
  add : ∀ f g, NaturalScalarFamilyCondition A f → NaturalScalarFamilyCondition A g → NaturalScalarFamilyCondition A fun τ => f τ + g τ
  sub : ∀ f g, NaturalScalarFamilyCondition A f → NaturalScalarFamilyCondition A g → NaturalScalarFamilyCondition A fun τ => f τ - g τ
  mul : ∀ f g, NaturalScalarFamilyCondition A f → NaturalScalarFamilyCondition A g → NaturalScalarFamilyCondition A fun τ => f τ * g τ
  div : ∀ f g, NaturalScalarFamilyCondition A f → NaturalScalarFamilyCondition A g → NaturalScalarFamilyCondition A fun τ => f τ / g τ
  det : ∀ (r : ℕ) (M : ∀ τ : supported_on K, Matrix (Fin r) (Fin r) τ.k), (∀ i j, NaturalScalarFamilyCondition A fun τ => M τ i j) →
    NaturalScalarFamilyCondition A fun τ => (M τ).det

structure RationalAdjointSpanLaws : Prop where
  congr : ∀ f g, Mat_100 A f → (∀ᶠ τ in gen K, f τ = g τ) → Mat_100 A g
  atom : ∀ f, NaturalScalarFamilyCondition A f → Mat_100 A fun τ => τ.v (f τ)
  zero : Mat_100 A fun _ => 0
  one : Mat_100 A fun _ => 1
  mul : ∀ f g, Mat_100 A f → Mat_100 A g → Mat_100 A fun τ => f τ * g τ
  inv : ∀ f, Mat_100 A f → Mat_100 A fun τ => (f τ)⁻¹
  pow : ∀ f (n : ℕ), Mat_100 A f → Mat_100 A fun τ => f τ ^ n
  max : ∀ f g, Mat_100 A f → Mat_100 A g → Mat_100 A fun τ => max (f τ) (g τ)
  min : ∀ f g, Mat_100 A f → Mat_100 A g → Mat_100 A fun τ => min (f τ) (g τ)
  prod : ∀ (ι : Type) (s : Finset ι) (f : ι → supported_on K → ℝ), (∀ i ∈ s, Mat_100 A (f i)) → Mat_100 A fun τ => ∏ i ∈ s, f i τ
  sup : ∀ (ι : Type) [Finite ι] (f : ι → supported_on K → ℝ), (∀ i, Mat_100 A (f i)) → Mat_100 A fun τ => ⨆ i, f i τ
  inf : ∀ (ι : Type) [Finite ι] (f : ι → supported_on K → ℝ), (∀ i, Mat_100 A (f i)) → Mat_100 A fun τ => ⨅ i, f i τ

structure LogarithmicAdjointLaws : Prop where
  congr : ∀ f g, EvenFourPointInequality A f → (∀ᶠ τ in gen K, f τ = g τ) → EvenFourPointInequality A g
  log : ∀ f, Mat_100 A f → EvenFourPointInequality A fun τ => Real.log (f τ)
  zero : EvenFourPointInequality A fun _ => 0
  add : ∀ f g, EvenFourPointInequality A f → EvenFourPointInequality A g → EvenFourPointInequality A fun τ => f τ + g τ
  neg : ∀ f, EvenFourPointInequality A f → EvenFourPointInequality A fun τ => -f τ
  int : ∀ f (n : ℤ), EvenFourPointInequality A f → EvenFourPointInequality A fun τ => n * f τ
  max : ∀ f g, EvenFourPointInequality A f → EvenFourPointInequality A g → EvenFourPointInequality A fun τ => max (f τ) (g τ)
  min : ∀ f g, EvenFourPointInequality A f → EvenFourPointInequality A g → EvenFourPointInequality A fun τ => min (f τ) (g τ)
  inf : ∀ (ι : Type) [Finite ι] (f : ι → supported_on K → ℝ), (∀ i, EvenFourPointInequality A (f i)) → EvenFourPointInequality A fun τ => ⨅ i, f i τ

end

def PolynomialPullbackAxioms : Prop := ∀ (K : Type) [Field K] (A : Subfield K), ParametricPolynomialLaws A

def radial_contraction_valuation_extension_condition : Prop := ∀ (K : Type) [Field K] (S T : Finset K), (∀ τ : supported_on K, 0 ≤ τ.ana_100 S ∧
  τ.ana_100 (S ∪ T) = max (τ.ana_100 S) (τ.ana_100 T) ∧ (∀ a ∈ S, τ.v (τ.φ a) ≤ τ.ana_100 S) ∧ (∀ a, τ.ana_100 {a} = τ.v (τ.φ a)) ∧
    (S.Nonempty → ∃ a ∈ S, τ.ana_100 S = τ.v (τ.φ a))) ∧
  ∀ᶠ τ in gen K, τ.ana_100 (S * T) = τ.ana_100 S * τ.ana_100 T ∧ (0 < τ.ana_100 S ↔ ∃ a ∈ S, a ≠ 0)

def RationalSpanRules : Prop := ∀ (K : Type) [Field K] (A : Subfield K), RationalAdjointSpanLaws A
def PolynomialBoundPullback : Prop := ∀ (K : Type) [Field K] (A : Subfield K), LogarithmicAdjointLaws A

def projective_image_intermediate_field_condition : Prop := ∀ (K J : Type) [Field K] [Fintype J] (A : Subfield K) (r : ℕ)
  (M : ∀ τ : supported_on K, Matrix (Fin r) J τ.k) (ω : supported_on K → J → ℝ), (∀ i j, NaturalScalarFamilyCondition A fun τ => M τ i j) →
  (∀ j, Mat_100 A fun τ => ω τ j) → Mat_100 A (fun τ => valuation_constant τ.v (M τ) (ω τ)) ∧ Mat_100 A (fun τ => valuation_scale τ.v (M τ) (ω τ)) ∧
    ∀ p : ∀ τ : supported_on K, Fin r → τ.k, (∀ i, NaturalScalarFamilyCondition A fun τ => p τ i) → Mat_100 A fun τ => exists_finite_valuation_neighborhood τ.v (M τ) (ω τ) (p τ)

def real_valuation_condition_2 {K : Type} [Field K] (β : Valuation K ℝ≥0) : Prop := ∀ n : ℕ, n ≠ 0 → β n = 1

def BoundedArithmeticTheta {K : Type} [Field K] (S T : Finset K) : Prop := ∀ β : Valuation K ℝ≥0, real_valuation_condition_2 β → ∀ s ∈ S, ∃ t ∈ T, β s ≤ β t

def valuation_norm_comparison : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] (v : Valuation K ℝ≥0),
  ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a

def valuation_norm_extension : Prop := ∀ (R M : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field M] [Algebra R M]
  [IsFractionRing R M] (c : M), c ∉ (algebraMap R M).range →
    ∃ β : Valuation M ℝ≥0, (∀ a, β (algebraMap R M a) ≤ 1) ∧ 1 < β c

def Integral : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : Finset K) (y : K),
  (∀ β : Valuation K ℝ≥0, real_valuation_condition_2 β → (∀ a ∈ s, β a ≤ 1) → β y ≤ 1) → IsIntegral (Algebra.adjoin ℚ (s : Set K)) y

def derivation_scalar_integrality : Prop := ∀ (K : Type) [Field K] [CharZero K] (s : Finset K) (y : K),
  IsIntegral (Algebra.adjoin ℚ (s : Set K)) y → ∃ M L : ℕ, M ≠ 0 ∧ ∀ᶠ τ : supported_on K in gen K,
    (∀ a ∈ s, τ.v (τ.φ a) ≤ 1) →
    τ.v M * τ.v (τ.φ y) ≤ L ∧ (IsNonarchimedean τ.v → τ.v M * τ.v (τ.φ y) ≤ 1)

def operator_matrix_transport_and_adjoint : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T : Finset K), BoundedArithmeticTheta S T →
  ∃ M L : ℕ, M ≠ 0 ∧ L ≠ 0 ∧ ∀ᶠ τ : supported_on K in gen K, τ.v M * τ.ana_100 S ≤ L * τ.ana_100 T ∧
    (IsNonarchimedean τ.v → τ.v M * τ.ana_100 S ≤ τ.ana_100 T)

def Algebraic_1 : Prop := ∀ (K : Type) [Field K] [CharZero K] (H S : Finset K), 1 ∈ H →
  Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K → ∃ (f : K) (n : ℕ), f ≠ 0 ∧ BoundedArithmeticTheta ({f} * S) (H ^ n)

def power_series_lift_of_generators {K : Type} (φ : K → base_field) (S : Finset K) : ℝ := height_1 fun a : S => φ a

def finite_tuple_predicate (p : ∀ (I : Type) (_ : Filter I) (K : Type) [Field K] (_ : I → K → base_field) (κ : Type) [Finite κ],
    (κ → K) → Prop) : Prop := ∀ (I : Type) (U : Filter I) (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (φ : I → K → base_field) (κ : Type) [Finite κ] (a : κ → K), EventuallyFieldHom U (B := fun _ => base_field) φ →
    Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K → p I U K φ κ a

def number_field_zeta_condition : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => (∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  (∀ᶠ i in U, 0 ≤ power_series_lift_of_generators (φ i) S ∧ power_series_lift_of_generators (φ i) (S * T) = power_series_lift_of_generators (φ i) S + power_series_lift_of_generators (φ i) T) ∧
    (BoundedArithmeticTheta S T → ∃ C, ∀ᶠ i in U, power_series_lift_of_generators (φ i) S ≤ power_series_lift_of_generators (φ i) T + C)) ∧ (∀ f i, power_series_lift_of_generators (φ i) {f} = 0) ∧
  ∀ (ι : Type) [Fintype ι] (c : ι → K), ∀ᶠ i in U, power_series_lift_of_generators (φ i) (insert 1 (Finset.univ.image c)) = ht fun j => φ i (c j)

def absolute_valuation_compatibility_2 : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ (ι : Type) [Finite ι] (c : ι → K),
  ∃ C, ∀ᶠ i in U, ht (fun j => φ i (c j)) ≤ C * (ht (fun t => φ i (a t)) + 1)

def exists_valued_linear_form_bounds : Prop := ∀ (K L Ω : Type) [Field K] [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ i : K →+* Ω, (∀ A f, EvenFourPointInequality A f → Isn_100 fun b : AbsoluteValueExtensionPoint L t => f ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) ∧ ∀ (S : Finset K), ∀ s ∈ S, s ≠ 0 →
    Isn_100 (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S)) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S)) = ValuativeSubspaces.ht L t i ({s⁻¹} * S)

def affine_chart_data : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (S T H : Finset K) (m : ℕ), 1 ∈ H →
  (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) → Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ i : K →+* Ω,
    mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ T)) ≤
      mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => Real.log (supported_on.ana_100 ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩ S)) →
  ∃ (f : K) (n : ℕ), f ≠ 0 ∧ BoundedArithmeticTheta ({f} * T ^ (m * n + 1)) (S ^ (m * n) * H ^ n)

def absolute_valuation_condition_2 : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ S T : Finset K, (∃ s ∈ S, s ≠ 0) → (∃ s ∈ T, s ≠ 0) →
  ∀ f : supported_on K → ℝ, (∀ᶠ τ in gen K, f τ = Real.log (τ.ana_100 S) - Real.log (τ.ana_100 T)) → ∀ᶠ i in U,
    valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T' : Ext E, (∀ c ∈ S ∪ T, GeneratedFunctionAlgebra E (φ i c)) →
      (Function.support fun v => f ⟨base_field, φ i, T'.fin v⟩).Finite ∧
        T'.lie_word_functional_of_graph_condition (fun v => f ⟨base_field, φ i, v⟩) = finrank ℚ E * (power_series_lift_of_generators (φ i) S - power_series_lift_of_generators (φ i) T)

def HeightTransfer_1 : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ A f, EvenFourPointInequality A f →
  (∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ i : K →+* Ω,
    0 ≤ mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => f ⟨Ω, i, measure_estimate_of_continuous_graph b.1⟩) → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
  ∀ᶠ i in U, valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, GeneratedFunctionAlgebra E (φ i c)) →
    (Function.support fun v => f ⟨base_field, φ i, T.fin v⟩).Finite ∧
      -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.lie_word_functional_of_graph_condition fun v => f ⟨base_field, φ i, v⟩

def absolute_value_and_valuation_condition : Prop := valued_extension_condition.number_field_descent fun F _ _ _ => ∀ (c : base_field) (p : Polynomial F), p ≠ 0 → Polynomial.aeval c p = 0 →
  ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ p.natDegree * finrank ℚ F * ht ![c] ∧
    ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → v M * v c ≤ 1

def chart_good_locus : Prop := finite_tuple_predicate fun I U K _ φ κ _ a => ∀ A f, Mat_100 A f → ∃ C : ℝ, ∀ᶠ i in U,
  valued_extension_condition.number_field_descent fun F _ _ _ => (∀ t, GeneratedFunctionAlgebra F (φ i (a t))) → ∃ M : ℕ, M ≠ 0 ∧
    Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧
      ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → v M * f ⟨base_field, φ i, v⟩ ≤ 1

def absolute_value_compatibility_10 : Prop := ObservableFiltrationHypotheses
def absolute_valuation_bound : Prop := ObservableFiltrationHypotheses → square_corner_absolute_value_condition
def absolute_value_extension_condition_2 : Prop := ObservableFiltrationHypotheses → weighted_matrix_valuation_duality
def multivariate_polynomial_condition_11 : Prop := ObservableFiltrationHypotheses → Span
def intermediate_abs_bound : Prop := PolynomialPullbackAxioms
def valuation_equivalence_condition_2 : Prop := radial_contraction_valuation_extension_condition
def intermediate_abs_comparison : Prop := radial_contraction_valuation_extension_condition → RationalSpanRules
def intermediate_abs_condition : Prop := radial_contraction_valuation_extension_condition → RationalSpanRules → PolynomialBoundPullback
def intermediate_field_bounds_of_pullback_and_span : Prop := PolynomialPullbackAxioms → RationalSpanRules → projective_image_intermediate_field_condition
def absolute_value_restriction_condition_1 : Prop := TranscendentalPlaceData.bounded_valuation_restriction_condition → Val.absolute_value_compatibility_7 → Val.valuation_extension_compatibility_4 → valuation_norm_comparison
def absolute_value_comparison_condition_18 : Prop := valuation_norm_extension
def integral_extension_condition_60 : Prop := valuation_norm_comparison → valuation_norm_extension → Integral
def intermediate_field_polynomial_condition_21 : Prop := derivation_scalar_integrality
def admissibility_hypothesis : Prop := radial_contraction_valuation_extension_condition → Integral → derivation_scalar_integrality → operator_matrix_transport_and_adjoint
def valuation_norm_compatibility : Prop := Algebraic_1
def zeta_condition_of_matrix_continuity : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → radial_contraction_valuation_extension_condition → operator_matrix_transport_and_adjoint → number_field_zeta_condition
def valuation_norm_bound : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → Algebraic_1 → number_field_zeta_condition → absolute_valuation_compatibility_2
def valuation_normalization_condition_4 : Prop := ValuationNormMeanHypotheses → radial_contraction_valuation_extension_condition → exists_valued_linear_form_bounds
def polynomial_equation_condition : Prop := ValuationNormMeanHypotheses → ValuativeSubspaces.Dual → radial_contraction_valuation_extension_condition → exists_valued_linear_form_bounds → affine_chart_data
def absolute_value_domination_condition : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → absolute_valuation_condition_2
def index_block_hypothesis : Prop := ValuationNormMeanHypotheses → number_field_zeta_condition → exists_valued_linear_form_bounds → affine_chart_data → absolute_valuation_condition_2 → HeightTransfer_1
def valuation_continuity_condition_2 : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → absolute_value_and_valuation_condition
def mv_polynomial_restriction : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → radial_contraction_valuation_extension_condition → absolute_valuation_compatibility_2 → absolute_value_and_valuation_condition → chart_good_locus

structure EquivariantRadialContraction : Prop where
  exists_complementary_rank_minor : ObservableFiltrationHypotheses
  local_derivation_defect : square_corner_absolute_value_condition
  absolute_value_valuation_compat : weighted_matrix_valuation_duality
  span : Span
  alg : PolynomialPullbackAxioms
  mon : RationalSpanRules
  trop : PolynomialBoundPullback
  mat : projective_image_intermediate_field_condition
  archimedean_weight : absolute_valuation_compatibility_2
  valuation_matrix_of_block_normal_form : exists_valued_linear_form_bounds
  totals : absolute_valuation_condition_2
  transfer : HeightTransfer_1
  clear : chart_good_locus

end w_arith.ValuedFieldExtensions_5.RingExpr
