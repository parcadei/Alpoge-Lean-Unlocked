import P.CompactChartDensityGluing_M89898
import P.IdealBoundCondition_M94186

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] {s r : ℕ} (b : Fin s → k) (u : Fin r → Fin s → k)

def AdmissibleScale (A : Finset (MvPolynomial (Fin s) ℤ)) (Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ)) : Prop :=
  (∀ a, ∀ p ∈ A, aeval b p = 0 → ∑ i, u a i * prime_factors_at_chart b p i = 0) ∧
    ∀ n ≤ s, ∀ T : Fin n → Fin s, (∃ p ∈ Z n, aeval (b ∘ T) p = 0) ∨ LinearIndependent k fun t a => u a (T t)

end

def arithmetic_polynomial_condition_74 : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), AdmissibleScale b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, has_negligible_height v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → ValuativeRankOneBounds w b u p
def has_homogeneous_equations : Prop := ideal_bound_condition_2 → arithmetic_polynomial_condition_74

def admissible_scale_with_height_bounds : Prop := ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ number_field_descent fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → base_field, FieldPointFunctor F b → ∃ (r : ℕ) (u : Fin r → Fin s → base_field), AdmissibleScale b u A Z ∧
      EquivariantHeightBounds F b u (ε * (ht b + 1))
def has_rational_specialization : Prop := AbsoluteValueExtensionLaws → MatrixSplittingConditions → arithmetic_polynomial_condition_74 → admissible_scale_with_height_bounds

def arithmetic_polynomial_bound_4 : Prop := ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  number_field_descent fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → base_field, FieldPointFunctor F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → base_field), polynomial_direction_condition_1 p.2 b u ∧ EquivariantHeightBounds F b u (ε * (ht b + 1))
def number_field_polynomial_height_condition_1 : Prop := admissible_scale_with_height_bounds → witt_growth_condition → uniform_derivation_property → arithmetic_polynomial_bound_4

def dedekind_weight_of_arithmetic_subgroup : Prop := AbsoluteValueExtensionLaws → arithmetic_polynomial_bound_4 → DifferentialExactnessHypotheses → Core → is_arithmetic_subgroup → dedekind_weight_condition_2

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
