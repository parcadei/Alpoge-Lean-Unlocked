import P.RationalMatrixBound_M01284
import P.Core_M46478

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K NumberField Height MvPolynomial Module

structure PeriodValueModel (g N : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → FiniteRelationWitnesses (Fin g) N → L
  exi_130 : Adj_101 Ω
  torsion_subgroup_reduction : ∀ j, is_etale_polynomial_presentation i (y j) (exi_109 N Ω (j • a))
  dense : ∀ (Q : MvPolynomial (FiniteRelationWitnesses (Fin g) N) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (exi_109 N Ω (j • a)) Q = 0) →
    ∀ x, eval (exi_109 N Ω x) Q = 0

def PeriodValueModel.period_value_model_condition {g N : ℕ} {L : Type} [Field L] [NumberField L] (o : PeriodValueModel g N L) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, logHeight (o.y j) ≤ (η + ε) * j ^ 2

def five_parameter_condition (g N d c s : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : PeriodValueModel g N L) (η : ℝ),
  finrank ℚ L ≤ d → o.period_value_model_condition η → logHeight (o.y 0) ≤ c * (η + 1 + s * Real.log |(discr L : ℝ)|)

def integer_parameter_condition (g N d c : ℕ) (P : ℤ → Prop) : Prop := ∀ (L : Type) [Field L] [NumberField L] (o : PeriodValueModel g N L)
  (η : ℝ), finrank ℚ L ≤ d → P (discr L) → o.period_value_model_condition η → 1 + logHeight (o.y 0) ≤ c * η

def number_field_polynomial_condition_87 : Prop := ∀ g N d : ℕ, g ≠ 0 → 2 * matrix_dimension_bound_1 g ≤ N → 4 ∣ N →
  (NumberFieldPolynomials_2.number_field_polynomial_relation_1 → ∃ c, integer_parameter_condition g N d c fun _ => True) ∧
    (NumberFieldPolynomials_2.ValuationIntegralityCriterion → (∃ c, five_parameter_condition g N d c 1) ∧ ∀ D : ℕ, ∃ c, integer_parameter_condition g N d c (·.natAbs ≤ D))

end NumberFieldEmbeddings_1
