import P.ProjectiveTupleConditionIff_M65392
import P.MemCompositeValuationIff_M41888

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height IntermediateField
open w_arith.dyadic_derivation_condition (finite_point_condition LocallyScaledValuation)

namespace w_arith.ValuedFieldExtensions_1

def log_height_ratio_bound_by_discriminant : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m r β : ℕ) (τ : Fin p → K)
  (f : Fin (p + 1) → K) (t : Fin r → k) (D : Fin p → Derivation k K K) (u : Fin β → Fin p → K) (S : Finset k)
  (T₀ : Finset K), (⊤ : IntermediateField ℚ k).FG → IsTranscendenceBasis ℚ t → AlgebraicIndependent k τ → f 0 ≠ 0 →
  AlgebraicIndependent k (fun l : Fin p => f l.succ / f 0) → (∀ i, IsAlgebraic (adjoin k (Set.range τ)) (f i)) →
  (∀ a i, D a (τ i) = if a = i then 1 else 0) →
  (∀ b, dyadic_derivation_condition.complement_jacobian D (u b) ≠ 0 ∧ ∀ i, u b i ∈ adjoin k (Set.range τ ∪ Set.range f)) →
  (∀ a ∈ T₀, IsAlgebraic (adjoin k (Set.range τ)) a) → ∃ G₀ : Finset K, T₀ ⊆ G₀ ∧
    (∀ a ∈ G₀, a ∈ T₀ ∨ a ∈ adjoin k (Set.range τ ∪ Set.range f)) ∧ ∀ (C₁ : ℝ) (d : ℕ), ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F) (B : ℝ), finrank ℚ F = d → 0 ≤ B → (∀ a ∈ G₀, a ∈ z.A) →
      (∀ q : ℚ, (q : K) ∈ z.A) → (∃ a b, logHeight (fun i => z.val (f i)) ≤
        m * adelic_height (fun c => z.val (dyadic_derivation_condition.complement_jacobian D (u c))) (fun c i => z.val (u c i)) a b +
          C₁ * (finrank ℚ F + ∑ c ∈ S, logHeight₁ (z.val (algebraMap k K c)) + B)) → ∀ a ∈ G₀, logHeight₁ (z.val a) ≤
            C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap k K (t i))) + B)

def polynomial_value_compatibility : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X)
  (p m : ℕ) (E : IntermediateField L K) (τ : Fin p → E) (f : Fin (p + 1) → E) (T₀ : Finset E), HasTrdeg_1 L E p →
  Δ.projective_tuple_condition_1 m (fun a => (τ a : K)) (fun i => (f i : K)) → ∃ (r : ℕ) (t : Fin r → L) (G : Finset K) (G₀ : Finset E),
    AlgebraicIndependent ℚ t ∧ T₀ ⊆ G₀ ∧ ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint K F)
      (T : Finset F), finrank ℚ F = d → finite_point_condition z G → (∀ a ∈ G₀, (a : K) ∈ z.A) → (∀ q : ℚ, (q : K) ∈ z.A) →
      (∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.transform_graded_equations.PointTransferHypotheses z w) → ∀ a ∈ G₀, logHeight₁ (z.val (a : K)) ≤
        C * (1 + Real.log |(discr F : ℝ)| + ∑ i, logHeight₁ (z.val (algebraMap L K (t i))) + ∑ c ∈ T, logHeight₁ c)

def LocalFieldTower : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ProjectiveImageCriterion L K) (Δ : GradedEquationFamily X) (F N : Type)
  [Field F] [Algebra F L] [Field N] [NumberField N] (s : FieldValuedPoint K F) (π : FieldValuedPoint F N) (y : Fin (X.M + 1) → F)
  (T : Finset F) (w : FinitePlace N), projective_image_specialization_condition X s.A s.φ y → admissible_value_vector Δ T y → LocallyScaledValuation π →
  (∀ j l, aeval X.x (Δ.eqn j l) ∈ projective_image_subfield X F) → (∀ c ∈ T, c ∈ π.A ∧ w (π.val c) ≤ 1) →
    Δ.transform_graded_equations.PointTransferHypotheses (dyadic_derivation_condition.AlgebraicPoint.comp π s) w

end w_arith.ValuedFieldExtensions_1
