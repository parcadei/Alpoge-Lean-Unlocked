import P.IntermediateFieldContinuityCondition_M58522
import P.DefinableCoordinateBounds_M63038
import P.IndependentResidueFamily_M00897
import P.Count_M27893

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open UniformBounds_1 (uniform_hypersurface_condition lie_valuation_induction valuative_chart_principle PrimeFamilyCompatibility extension_valuation_condition IndependentTriple GeometricReductionHypotheses)
open UniformBounds_1.GeneralPosition_1 (CutOutInWeight_1 poi_100)
open UniformPoints_1.W (AdicFiberLiftingHypotheses)
open UniformPoints_1.S (definable_total_degree_le definable_coordinate_bounds)
open IntegralPolynomialRelations_3 (ZeroFreePolydisc RelativelyClosedPullbackField BoundedCentralizerWitness U)
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)
open Fintype (card)
open DynamicalSetting_1 (base_field Irred_1)
def directional_polynomial_function_condition (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ AdicFiberLiftingHypotheses k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra base_field K]
def projection_inverse_identities (T : Set (MvPolynomial (ι ⊕ ν) base_field)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def MultiplicativeBifiltration (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) base_field, ZeroFreePolydisc n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def derivation_tower_condition_1 (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra base_field K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) base_field) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra base_field K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, ZeroFreePolydisc s A) → p K ι N T κ
def differential_continuity_condition : Prop := directional_polynomial_function_condition 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, IntegralPolynomials.EffectiveForm_1.Alg_102 g (x ∘ T) (x b)) → GeneralType_1 ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → eval_eq_zero_of_mapped_theta_vanishing ℚ x ≤ eval_eq_zero_of_mapped_theta_vanishing ℚ y →
    IntegralPolynomials.EffectiveForm_1.Exceptional_1 C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def RankedValueSpace : Prop := directional_polynomial_function_condition 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra base_field K] [Fintype σ] (w : σ → K), RelativelyClosedPullbackField g w → GeneralType_1 base_field (adjoin base_field (range w)) → adjoin base_field (range w) ≠ ⊥ →
  ∃ P ∉ eval_eq_zero_of_mapped_theta_vanishing base_field w, ZeroFreePolydisc C P ∧ ∀ y : σ → base_field, (∀ i, y i ∈ FieldCoordinates_2.LevelFieldConditions g) → eval_eq_zero_of_mapped_theta_vanishing base_field w ≤ eval_eq_zero_of_mapped_theta_vanishing base_field y → eval y P = 0
def subst_hom_valuation_extension : Prop := ∀ (K ι : Type) [Field K] [Algebra base_field K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, RelativelyClosedPullbackField n ξ ∧ BoundedCentralizerWitness (G n) (eval_eq_zero_of_mapped_theta_vanishing base_field ξ) t
def field_point_uniform_lang_count_implication : Prop := PrimeFamilyCompatibility fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → eval_eq_zero_of_mapped_theta_vanishing k η ≤ eval_eq_zero_of_mapped_theta_vanishing k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ definable_total_degree_le F' w' → GeneralType_1 F' L' → GeneralType_1 F L
def number_field_subextension_bound : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → directional_polynomial_function_condition 7 3 fun s C => derivation_tower_condition_1 s fun K ι _ _ _ _ T κ => ∀ η : ι → K, RelativelyClosedPullbackField s η → BoundedCentralizerWitness C (eval_eq_zero_of_mapped_theta_vanishing base_field η) κ → (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e (projection_inverse_identities T κ)) → ∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e (projection_inverse_identities T η)
def intermediate_field_span_condition_1 : Prop := uniform_hypersurface_condition fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => definable_coordinate_bounds β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ definable_total_degree_le k (w p)}
  extension_valuation_condition k L → Irred_1 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, GeneralType_1 k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def exists_adjoint_weight_projector : Prop := directional_polynomial_function_condition 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra base_field K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → IntegralPolynomialRelations_3.HasBoundedRelationComplexity s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ eval_eq_zero_of_mapped_theta_vanishing K p ∧ ∀ l, MultiplicativeBifiltration C κ (p l)
def bounded_ratio_generators_of_general_type : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → directional_polynomial_function_condition 7 4 fun s C => derivation_tower_condition_1 s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ projection_inverse_identities T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), GeneralType_1 K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, MultiplicativeBifiltration C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def analytic_derivative_condition_66 : Prop := directional_polynomial_function_condition 7 2 fun s C => PrimeFamilyCompatibility fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → GeometricReductionHypotheses Ω R → IndependentTriple F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.PolynomialExpressionBound k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → GeneralType_1 F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ GeneralType_1 Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def general_type_subfield_existence_condition : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → intermediate_field_algebraicity_condition → directional_polynomial_function_condition 8 1 fun s C => derivation_tower_condition_1 s fun K _ _ _ _ N T η => RelativelyClosedPullbackField s η → (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e (projection_inverse_identities T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ projection_inverse_identities T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ projection_inverse_identities T η) → eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim η ξ) ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (Sum.elim η x)) ∧
    ∃ W ≤ adjoin base_field (range (Sum.elim η ξ)), W ≠ ⊥ ∧ GeneralType_1 base_field W
def number_field_subextension_hypothesis : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → intermediate_field_algebraicity_condition → directional_polynomial_function_condition 19 3 fun s C => derivation_tower_condition_1 s fun K ι _ _ _ N T η => RelativelyClosedPullbackField s η → (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e (projection_inverse_identities T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) base_field, ZeroFreePolydisc C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ projection_inverse_identities T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), eval_eq_zero_of_mapped_theta_vanishing base_field η ≤ eval_eq_zero_of_mapped_theta_vanishing base_field (fun i => (κ i : base_field)) →
    (∀ i, (fun l => (x (i, l) : base_field)) ∈ projection_inverse_identities T fun i => (κ i : base_field)) → eval (fun o => ((Sum.elim κ x o : ℚ) : base_field)) P = 0
def representation_family_condition (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := directional_polynomial_function_condition k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def number_field_subextension_criterion : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → intermediate_field_algebraicity_condition → representation_family_condition 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, UniformBounds_1.GeneralPosition_1.Dominates_1 e X) → complex_realization_condition C Ω X
def component_and_linear_image_closure_bounds : Prop := directional_polynomial_function_condition 7 3 fun s C => uniform_hypersurface_condition fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), CutOutInWeight_1 s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, CutOutInWeight_1 C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def matrix_growth_condition_1 : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → intermediate_field_algebraicity_condition → representation_family_condition 21 1 fun s C Ω X => CutOutInWeight_1 s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ poi_100 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred_1 X Z ∧ CutOutInWeight_1 C Z ∧ ∀ e, ¬ UniformBounds_1.GeneralPosition_1.Dominates_1 e Z
def ranked_value_intermediate_field_condition : Prop := ValuedFieldPolynomials_2.weighted_sequence_valuation_extension_condition → intermediate_field_algebraicity_condition → FieldPointFunctor.Uniform_1 ∧ FieldPointFunctor.Lang_1 ∧ FieldPointFunctor.Count_1
end UniformPoints_1.Y
