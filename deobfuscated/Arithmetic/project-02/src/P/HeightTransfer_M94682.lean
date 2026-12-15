import P.RationalAdjointSpan_M74189
import P.TranslatedThresholdFamily_M97857

noncomputable section

namespace w_arith.EffectiveForm_1

open MvPolynomial Module IntermediateFieldIndependence_2 DynamicalSetting_1 ValuedFieldExtensions_5
open ValuedFieldExtensions_5.RingExpr (measure_estimate_of_continuous_graph)
open scoped Classical

def absolute_value_integrality_condition : Prop := ∀ (σ : base_field →+* ℂ) (r m n N : ℕ) (y : ℕ → base_field), IndexedFunctionCompatibility r y → AlgebraicCoordinateData r (σ ∘ y) (m + 1) n N →
  height_1 (fun i : Fin r => y (2 * i + 1)) ≤ height_1 (fun i : Fin r => y (2 * i)) +
    ht (fun i : Fin (2 * r) => y i) / (m + 1) + (N + 2).factorial

def HeightLe_1 : Prop := ∀ (P : Type) [Pol_100 P] (I J : P → Type) [∀ π, Finite (I π)] [∀ π, Finite (J π)]
  (R : ∀ π, (I π ⊕ J π → ℂ) → Prop) (m : P → ℕ), subgroup_growth_condition I → subgroup_growth_condition J → uniform_complex_relation (fun π => I π ⊕ J π) R → SublatticeShiftAndTailConditions m →
  ∃ C : P → ℝ, SublatticeShiftAndTailConditions C ∧ ∀ π, (∀ (L : Subfield ℂ) (τ : ℂ), TrivialPolynomialReduction L τ → ∀ s ≠ 0, ∀ t ≠ 0, R π (Sum.elim s t) →
    period_embedding_of_projective_criterion L τ t ≤ period_embedding_of_projective_criterion L τ s) → ∀ (σ : base_field →+* ℂ), ∀ s ≠ 0, ∀ t ≠ 0, R π (σ ∘ Sum.elim s t) →
      height_1 t ≤ height_1 s + ht (Sum.elim s t) / (m π + 1) + C π

def specialized_root_height_bound : Prop := ∀ (κ : Type) [Finite κ] (p : MvPolynomial (Option κ) ℤ) (σ : base_field →+* ℂ) (a : κ → base_field)
  (y : base_field) (t : ℂ), aeval (fun o : Option κ => o.elim y a) p = 0 →
  aeval (fun o : Option κ => o.elim t (σ ∘ a)) p ≠ 0 → ht ![y] ≤ (primrec_homogeneous_vanishing_bound p + 1) ^ 2 * (ht a + 1) ∧
    valued_extension_condition.number_field_descent fun F _ _ _ => (∀ j, GeneratedFunctionAlgebra F (a j)) → ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ primrec_homogeneous_vanishing_bound p ∧
      Polynomial.aeval y q = 0

def finite_coordinate_family_condition (p : ∀ (P : Type) [Pol_100 P] (V κ : P → Type) [∀ π, Finite (κ π)] (_ : ∀ π, κ π → V π),
    (∀ π, (V π → ℂ) → Prop) → Prop) : Prop := ∀ (P : Type) [Pol_100 P] (V κ : P → Type) [∀ π, Finite (κ π)]
  (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), subgroup_growth_condition κ → uniform_complex_relation V R → (∀ π, complex_realization_condition (a π) (R π)) → p P V κ a R

def absolute_valuation_compatibility_2 : Prop := finite_coordinate_family_condition fun P _ V _ _ a R => ∀ (I : P → Type) [∀ π, Finite (I π)] S, supported_family_condition V I S →
  ∃ c : P → ℕ, SublatticeShiftAndTailConditions c ∧ ∀ π (σ : base_field →+* ℂ) (y : V π → base_field) v, R π (σ ∘ y) →
    ht (S π ⟨base_field, y, v⟩) ≤ c π * (ht (y ∘ a π) + 1) ∧ valued_extension_condition.number_field_descent fun F _ _ _ => (∀ j, GeneratedFunctionAlgebra F (y (a π j))) → ∀ i,
      ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ c π ∧ Polynomial.aeval (show base_field from S π ⟨base_field, y, v⟩ i) q = 0

def chart_good_locus : Prop := finite_coordinate_family_condition fun P _ V _ _ a R => ∀ f, Mat_100 V f → ∃ C : P → ℝ, SublatticeShiftAndTailConditions C ∧
  ∀ π (σ : base_field →+* ℂ) (y : V π → base_field), R π (σ ∘ y) → valued_extension_condition.number_field_descent fun F _ _ _ => (∀ j, GeneratedFunctionAlgebra F (y (a π j))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C π * (ht (y ∘ a π) + 1)) ∧
      ∀ v : AbsoluteValue base_field ℝ, IsNonarchimedean v → v M * f π ⟨base_field, y, v⟩ ≤ 1

def HeightTransfer_1 : Prop := finite_coordinate_family_condition fun P _ V _ _ a R => ∀ f (ε : P → ℝ), EvenFourPointInequality V f → (SublatticeShiftAndTailConditions fun π => (ε π)⁻¹) →
  ∃ C : P → ℝ, SublatticeShiftAndTailConditions C ∧ ∀ π, 0 < ε π → (∀ (L : Subfield ℂ) (τ : ℂ), TrivialPolynomialReduction L τ → ∀ x, R π x →
    0 ≤ mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L τ => f π ⟨ℂ, x, measure_estimate_of_continuous_graph b.1⟩) → ∀ (σ : base_field →+* ℂ) (y : V π → base_field), R π (σ ∘ y) →
      valued_extension_condition.number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ v, GeneratedFunctionAlgebra E (y v)) → Data_1.absolute_value_profile_condition T (fun v => f π ⟨base_field, y, v⟩) ∧
        -(finrank ℚ E * (ε π * ht (y ∘ a π) + C π)) ≤ T.lie_word_functional_of_graph_condition fun v => f π ⟨base_field, y, v⟩

def integral_absolute_value_condition_3 : Prop := RingExpr.affine_chart_data → RingExpr.Integral → ValuationBoundMonotonicity → intermediate_field_absolute_bounds
def absolute_integral_condition : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → Data_1.translated_threshold_height_condition → ValuationBoundMonotonicity → absolute_value_integrality_condition
def absolute_value_integral_bound : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → polynomial_subfield_criterion_2 → PredicateClosureAxioms → AnalyticGraphCriterion → intermediate_field_norm_condition → ValuationBoundMonotonicity → absolute_value_integrality_condition → HeightLe_1
def number_field_extension_condition_47 : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → Data_1.translated_threshold_height_condition → specialized_root_height_bound
def valuation_norm_bound : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → Data_1.siegel_family_valued_extension_condition → PredicateClosureAxioms → AnalyticGraphCriterion → OrderedRootData → specialized_root_height_bound → absolute_valuation_compatibility_2
def mv_polynomial_restriction : Prop := valued_extension_condition.AbsoluteValueExtensionLaws → RingExpr.absolute_value_and_valuation_condition → PolynomialPullbackAxioms → absolute_valuation_compatibility_2 → chart_good_locus
def index_block_hypothesis : Prop := ValuationNormMeanHypotheses → valued_extension_condition.AbsoluteValueExtensionLaws → Data_1.translated_threshold_height_condition → PredicateClosureAxioms → AnalyticGraphCriterion → PolynomialPullbackAxioms → HeightLe_1 →
  absolute_valuation_compatibility_2 → HeightTransfer_1

end w_arith.EffectiveForm_1
