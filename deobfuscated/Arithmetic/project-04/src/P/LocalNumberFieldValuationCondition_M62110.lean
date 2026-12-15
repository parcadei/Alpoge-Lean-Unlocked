module
public import P.NumberFieldValuationHypothesis_M79652
public import P.ArithmeticSchemeCondition_M82565
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace w_arith.V.SchemeSetting_1 ProperIntegralVariety

def divisor_place_condition_of_local_logs : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s)
  (D : V.CartierDivisor) (f : Fin (q + 1) → V.K) (l : V.local_model), (∀ i, D.regular_on_affine (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F),
    ∃ i, 𝒜.local_reconstruction_condition P w i ∧ l F P w = -Real.log (w.norm (P.value_1 (f i)))) → D.divisor_place_condition l

def local_number_field_valuation_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (D : V.CartierDivisor),
  ∃ l, D.divisor_place_condition l

def etale_extension_condition : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k),
  (∀ ω, ω ≠ 0 → ∃ K : V.CartierDivisor, K.is_admissible_volume_form ω) ∧ ∃ K : V.CartierDivisor, K.ExponentialIntegrabilityBounds

def uniform_matrix_estimate : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (ι : Type) [Fintype ι]
  (D : ι → V.CartierDivisor) (l : ι → V.local_model) (n : ι → ℤ) (f : V.K), (∀ i, (D i).divisor_place_condition (l i)) → f ≠ 0 →
  (∀ x, formal_series_relation x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∉ Z →
      Real.log (w.norm (P.value_1 f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def etale_valuation_condition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (A : V.CartierDivisor)
  (l : V.local_model) (M : ℕ) (σ : Fin M → V.K), A.divisor_place_condition l → (∀ i, A.Wei_100 1 (σ i)) →
  (∀ x, ∃ i, is_unit_at x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.value_1 (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.height_1 P - Height.logHeight (P.value_1 ∘ σ) / finrank k F| ≤ C

def etale_valuation_condition_5 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (A : V.CartierDivisor) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.divisor_coordinate_condition m σ → A.projective_measure_condition

def etale_valuation_condition_3 : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → local_equation_condition h

def vojta_condition_of_etale_local_equations : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (D : V.CartierDivisor) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → ideal_sheaf_condition_2 I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.vojta_conjecture_for_places

def is_etale_at_place_1 : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, formal_series_relation x f) → f ∈ O) →
    ∃ x ∈ U.1, Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)

def unique_center_of_dominating_valuation : Prop := ∀ (k : Type) [Field k] (V : ProperIntegralVariety k) (O : ValuationSubring V.K) (x y : V.X),
  Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K) → Dominates_1 O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def is_nonarchimedean_place : Prop := AbsoluteValueExtensionLaws → number_field_valuation_condition_115 → is_etale_at_place_1 → unique_center_of_dominating_valuation → divisor_place_condition_of_local_logs
def condition_at_finite_places : Prop := number_field_valuation_hypothesis_5 → divisor_place_condition_of_local_logs → local_number_field_valuation_condition
def is_normalized_valuation : Prop := affine_generators_exist → function_field_fraction_of_stalk → number_field_valuation_condition_199 → number_field_valuation_approximation →
  intermediate_field_arithmetic_condition → etale_extension_condition
def is_trivial_valuation : Prop := AbsoluteValueExtensionLaws → number_field_valuation_hypothesis_5 → adapted_derivation_basis → number_field_valuation_condition_115 → local_valuation_condition_1 →
  local_number_field_condition → ∀ G, vojta_conjecture G → uniform_matrix_estimate
def is_discrete_place : Prop := AbsoluteValueExtensionLaws → number_field_valuation_hypothesis_5 → adapted_derivation_basis → number_field_valuation_condition_115 → local_valuation_condition_1 →
  local_number_field_condition → ∀ G, vojta_conjecture G → etale_valuation_condition_2
def is_etale_at_place : Prop := independent_family_card_le_degree_power → number_field_valuation_hypothesis_5 → adapted_derivation_basis → exists_valuation_center_1 → etale_valuation_condition_5

end w_arith.MonotoneChainCompleteness
