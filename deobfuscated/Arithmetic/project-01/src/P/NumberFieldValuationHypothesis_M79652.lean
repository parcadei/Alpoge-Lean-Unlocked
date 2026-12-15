module
public import P.AbsoluteValueExtensionLaws_M72557

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open NumberField Module TopologicalSpace w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

def bounded_degree_over (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K] (b : ι → K) (e : ℕ) (f : K) : Prop :=
  ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∀ B, 1 ≤ B → (∀ i, O.valuation (b i) ≤ B) →
    O.valuation f ≤ B ^ e

def common_multiplier_for_bounded_degree : Prop := ∀ (k K ι : Type) [Field k] [Field K] [Algebra k K] [Finite ι] (n : ℕ) (τ : Fin n → K)
  (b : ι → K), IsTranscendenceBasis k τ → ∃ (q : MvPolynomial (Fin n) k) (c : ℕ), q ≠ 0 ∧
    ∀ i, bounded_degree_over k τ c (MvPolynomial.aeval τ q * b i)

def trace_polynomial_representation : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n e : ℕ) (τ : Fin n → K) (f : K),
  AlgebraicIndependent k τ → bounded_degree_over k τ e f → ∃ Q : MvPolynomial (Fin n) k, (∀ i, Q.degreeOf i ≤ e) ∧
    (Algebra.trace (IntermediateField.adjoin k (Set.range τ)) K f : K) = MvPolynomial.aeval τ Q

def independent_family_card_le_degree_power : Prop := ∀ (k K ι : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (b : ι → K), IsTranscendenceBasis k τ → (⊤ : IntermediateField k K).FG → ∃ C : ℕ,
    ∀ (e N : ℕ) (f : Fin N → K), LinearIndependent k f → (∀ j, bounded_degree_over k b e (f j)) → N ≤ C * (e + 1) ^ n

def number_field_valuation_hypothesis_5 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (ι : Type) [Finite ι]
  (D : ι → V.CartierDivisor), ∃ (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s), (∀ i, ∃ x, x ∈ (𝒜.U i).1) ∧
    ∀ a i, ∃ f, (D a).regular_on_affine (𝒜.U i) f

def valuation_comparison_condition_6 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (A : V.CartierDivisor), A.projective_measure_condition →
  ∃ m σ, A.divisor_coordinate_condition m σ

def number_field_valuation_condition_115 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (ι : Type) (t : ι → V.K) (f : V.K),
  f ∈ Algebra.adjoin k (Set.range t) → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F)
    (w : Place_1 F), (∀ j, formal_series_relation P.pt (t j)) → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
      formal_series_relation P.pt f ∧ w.norm (P.value_1 f) ≤ w.bound N'

def local_denominator_clearing : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (W : V.X → V.X.Opens),
  (∃ x, x ∈ U.1) → (∀ x, x ∈ W x) → ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K),
    (∀ a, ∀ y ∈ U.1, formal_series_relation y (g a) ∧ formal_series_relation y (c a) ∧ (is_unit_at y (g a) → y ∈ W (x a))) ∧
    ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → formal_series_relation y f) →
      ∃ e : ℕ, ∀ y ∈ U.1, formal_series_relation y (g a ^ e * f)

def local_valuation_condition_1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (D : V.CartierDivisor) (l : V.local_model)
  (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), D.divisor_place_condition l → D.regular_on_affine U f →
  HomogeneousVanishingPoint U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
    P.pt ∈ U.1 → P.pt ∉ D.log_has_finite_support_of_finite_ne_one → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (w.norm (P.value_1 f))| ≤ Real.log (w.bound N')

def finite_support_of_divisor_place_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (D : V.CartierDivisor) (l : V.local_model),
  D.divisor_place_condition l → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ D.log_has_finite_support_of_finite_ne_one →
    (l F P).support.Finite

def local_number_field_condition : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k),
  (∀ Φ : Set V.K, Φ.Finite → 0 ∉ Φ → ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, ∀ f ∈ Φ, is_unit_at x f) ∧
  (∀ D : V.CartierDivisor, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ D.log_has_finite_support_of_finite_ne_one ⊆ Z) ∧
  ∀ (ι : Type) [Finite ι] (Z : ι → Closeds V.X), (∀ i, Z i ≠ ⊤) → ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ ∀ i, Z i ≤ Z'

def fiber_sum_absolute_value_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Place_1 k)), ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (T : Finset (Place_1 F)), (∀ w ∈ T, ∃ v ∈ S, w.height_one_prime_extension_condition v) →
    ∑ w ∈ T, w.log_residue_norm ≤ C * finrank k F

def valuative_independence_criterion : Prop := common_multiplier_for_bounded_degree → trace_polynomial_representation → independent_family_card_le_degree_power
def arithmetic_valuation_condition_1 : Prop := exists_nonzero_integral_primitive_element → affine_generators_exist → function_field_fraction_of_stalk → number_field_valuation_condition_199 → number_field_valuation_hypothesis_5
def finite_set_bound_reduction : Prop := independent_family_card_le_degree_power → number_field_valuation_hypothesis_5 → adapted_derivation_basis → exists_valuation_center_1 → valuation_comparison_condition_6
def place_compatibility_2 : Prop := AbsoluteValueExtensionLaws → number_field_valuation_condition_115
def local_valuation_of_absolute_value_extension : Prop := AbsoluteValueExtensionLaws → number_field_valuation_condition_115 → local_denominator_clearing → local_valuation_condition_1
def local_norm_bound : Prop := AbsoluteValueExtensionLaws → finite_support_of_divisor_place_condition
def local_degree_condition_2 : Prop := AbsoluteValueExtensionLaws → fiber_sum_absolute_value_condition
def number_field_valuation_product_condition : Prop := AbsoluteValueExtensionLaws → number_field_valuation_hypothesis_5 → valuation_comparison_condition_6 → adapted_derivation_basis → number_field_valuation_approximation → number_field_extension_condition_11 →
  number_field_valuation_condition_115 → local_valuation_condition_1 → local_number_field_condition → ∀ G₀, vojta_conjecture G₀ → ∀ G,
    (vojta_bound_condition_2 G → finite_arithmetic_condition_2) ∧ (vojta_height_condition G → finite_number_field_condition_8)
def valuation_criterion_reduction : Prop := AbsoluteValueExtensionLaws → finite_support_of_divisor_place_condition → local_number_field_condition → fiber_sum_absolute_value_condition →
  (finite_arithmetic_condition_2 → finite_arithmetic_family_condition ∧ finite_arithmetic_bound) ∧ (finite_number_field_condition_8 → number_field_finite_set_condition_2)

end w_arith.MonotoneChainCompleteness
