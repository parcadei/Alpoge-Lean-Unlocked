import P.Core_M92971
import P.WeightedIrreducibilityBounds_M33179
import P.PowerSeriesEvaluationCondition_M24435
import P.ExistsSpanningFieldGenerators_M03006
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open PolynomialExtensions_1 (ad_action_eq_commutator)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace IntegralPolynomialRelations_3

def automorphic_norm_identity_1 (K : Type) : PolynomialMethods.EvenAutomorphicFunctionConditions K := ⟨Unit, fun _ x y => x = y⟩
def automorphic_norm_identity (K : Type) [Field K] : PolynomialMethods.EvenAutomorphicFunctionConditions K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def uniform_local_cover_condition (P : ∀ (K σ κ : Type) [Field K] [Algebra base_field K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra base_field K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def lie_valuation_induction (P : ∀ (K σ κ : Type) [Field K] [Algebra base_field K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  uniform_local_cover_condition fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def valuation_tuple_equivalent {σ K K' : Type} [Field K] [Algebra base_field K] [Field K'] [Algebra base_field K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, ZeroFreePolydisc g P → ZeroFreePolydisc g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def field_valuation_hypothesis : Prop := uniform_local_cover_condition fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ base_field, ZeroFreePolydisc g P → (∀ e, ZeroFreePolydisc g (homogeneousComponent e P)) ∧
    (∀ i, ZeroFreePolydisc (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ base_field, (∀ i, ZeroFreePolydisc g (f i)) → ZeroFreePolydisc (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ base_field, (∀ i, ZeroFreePolydisc g (f i)) → ∀ b ≤ g, ZeroFreePolydisc (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, ZeroFreePolydisc (U 1 g) (rename f P)) ∧ ∀ c : σ → base_field, (∀ i, NormalizedWeightCoordinates g (c i)) → NormalizedWeightCoordinates (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ base_field, (∀ l, ZeroFreePolydisc g (f l)) → ZeroFreePolydisc (U 1 g) (∑ l, f l) ∧ ZeroFreePolydisc (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, Bounded_1 g H → ZeroFreePolydisc (g + 2) (map (algebraMap ℤ base_field) H)) ∧ {P : MvPolynomial σ base_field | ZeroFreePolydisc g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ base_field) | ideal_degree_condition g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, ZeroFreePolydisc g P ∧ aeval z P = 0) → Exceptional_1 (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent base_field y → {a | PolynomialExpressionBound y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, PolynomialExpressionBound y g (w l)) →
    (∀ a, quadratic_form_smul_sub g w a → PolynomialExpressionBound y (U 1 g) a) ∧ ∀ δ : Derivation base_field K K, (∀ t, PolynomialExpressionBound y g (δ (y t))) → ∀ l, PolynomialExpressionBound y (U 1 g) (δ (w l))
def number_field_valuation_product_condition_1 : Prop := lie_valuation_induction fun K σ _ _ _ _ _ g => PolynomialMethods.K.automorphic_norm_condition (automorphic_norm_identity_1 K) ∧ PolynomialMethods.K.automorphic_norm_condition (automorphic_norm_identity K) ∧ (Uncountable K → PolynomialMethods.K.automorphic_norm_condition_1 (automorphic_norm_identity_1 K)) ∧
  (∀ c : K, PolynomialMethods.is_dependent_over_set g c → ∃ c', NormalizedWeightCoordinates (g + 2) c' ∧ algebraMap base_field K c' = c) ∧ (∀ c, NormalizedWeightCoordinates g c → PolynomialMethods.is_dependent_over_set (U 1 g) (algebraMap base_field K c)) ∧
  (∀ S : Set (σ → K), (HasBoundedRelationComplexity g S → PolynomialMethods.expression_bound_condition (automorphic_norm_identity_1 K) (U 2 g) fun _ z => z ∈ S) ∧ (PolynomialMethods.expression_bound_condition (automorphic_norm_identity_1 K) g (fun _ z => z ∈ S) → HasBoundedRelationComplexity (U 2 g) S))
def automorphic_norm_condition : Prop := lie_valuation_induction fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra base_field L] (z : σ → L) (z' : σ → K) (w : κ → L), WeightedIrreducibilityBounds (U 9 g) z z' →
    ∃ w', WeightedIrreducibilityBounds g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → base_field, (∀ i, NormalizedWeightCoordinates (U 9 g) (c i)) ∧ WeightedIrreducibilityBounds g z c) ∧
  (∀ S : Set (σ → base_field), HasBoundedRelationComplexity g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, NormalizedWeightCoordinates (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → valuation_tuple_equivalent (U 9 g) O z O' z' → ∃ w', valuation_tuple_equivalent g O (Sum.elim z w) O' (Sum.elim z' w')
def eventual_linear_change_height_criterion : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, eval_eq_zero_of_mapped_theta_vanishing k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, eval_eq_zero_of_mapped_theta_vanishing Ω z = p

def valuation_tuple_number_field_condition_1 : Prop := lie_valuation_induction fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → HasBoundedRelationComplexity g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, bounded_ideal_complexity (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, ZeroFreePolydisc (U 15 g) P ∧ map (algebraMap base_field K) P = f})) ∧
  ∀ V : Submodule base_field (σ → base_field), HasBoundedRelationComplexity g (V : Set (σ → base_field)) → V = Submodule.span base_field {c ∈ V | ∀ i, NormalizedWeightCoordinates (U 15 g) (c i)}
def general_type_finite_sup_condition : Prop := uniform_local_cover_condition fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, HasBoundedRelationComplexity g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ base_field), p.IsPrime ∧ ideal_degree_condition (U 20 g) p ∧ p ≤ eval_eq_zero_of_mapped_theta_vanishing base_field z ∧ ∀ z', BoundedCentralizerWitness g p z' → z' ∈ S
def number_field_place_condition_2 : Prop := uniform_local_cover_condition fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), RelativelyClosedPullbackField g a → (∀ l, quadratic_form_smul_sub g a (b l)) → RelativelyClosedPullbackField (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ base_field), ideal_degree_condition g I → ∀ p ∈ I.minimalPrimes, ideal_degree_condition (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ base_field), p.IsPrime → (∃ P ∉ p, ZeroFreePolydisc (U 2 g) P ∧ ∀ Q ∉ p, ZeroFreePolydisc g Q → Q ∣ P) ∧
    ∃ P ∉ p, ZeroFreePolydisc (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, ZeroFreePolydisc g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), bounded_ideal_complexity g (eval_eq_zero_of_mapped_theta_vanishing base_field a) → bounded_ideal_complexity (U 20 g) (eval_eq_zero_of_mapped_theta_vanishing base_field (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), RelativelyClosedPullbackField g a → Transcendental (adjoin base_field (Set.range a)) t → RelativelyClosedPullbackField (g + 1) fun o : Option σ => o.elim t a
def independent_tuple_expression_bounds : Prop := uniform_local_cover_condition fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent base_field y → ((∀ l, PolynomialExpressionBound y g (a l)) → RelativelyClosedPullbackField (U 60 g) a) ∧
  ((∀ l, ideal_tuple_condition y g (a l)) → bounded_ideal_complexity (U 40 g) (eval_eq_zero_of_mapped_theta_vanishing base_field a)) ∧ (RelativelyClosedPullbackField g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ vanishing_of_monomial_relations (Set.range y) → PolynomialExpressionBound y (U 40 g) (a l))
def intermediate_field_elimination_condition_1 : Prop := uniform_local_cover_condition fun K σ _ _ _ _ _ g => ∀ a : σ → K, (RelativelyClosedPullbackField g a → ∀ c : σ → base_field, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span base_field {c' : σ → base_field | ∑ i, c' i • a i = 0 ∧ ∀ i, NormalizedWeightCoordinates (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ base_field, P.totalDegree ≤ g → RelativelyClosedPullbackField g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', ZeroFreePolydisc (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def valuation_tuple_number_field_condition : Prop := uniform_local_cover_condition fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), RelativelyClosedPullbackField g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over base_field O → sup_coordinate_valuation O a ≤ sup_coordinate_valuation O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → base_field) (β : κ → base_field),
    eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim a b) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim α β) → (∀ v : NumberField.InfinitePlace base_field, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : local_approximation_bound, q.v N * sup_coordinate_valuation q.1 α ≤ sup_coordinate_valuation q.1 β) ∧ (α ≠ 0 → affineHeight_1 α ≤ affineHeight_1 β + U 91 g)
def uniform_card_bound_of_log_height_le : Prop := (∀ g (a : base_field), (minpoly ℚ a).natDegree ≤ g → ad_action_eq_commutator a ≤ g → NormalizedWeightCoordinates (U 1 g) a) ∧
  FieldCoordinates_2.power_series_evaluation_condition fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ LevelFieldConditions g) → ∃ E : translated_modular_norm, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, PolynomialExpressionBound M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end IntegralPolynomialRelations_3
