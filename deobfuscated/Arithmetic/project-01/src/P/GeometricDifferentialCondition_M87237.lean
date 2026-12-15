module
public import P.PeriodPointOpenSetCondition_M48316

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry

def geometric_differential_condition_5 : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def differential_chart_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ f : A.coordinate_field_of_two_families, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M w)).left ⁻¹ᵁ W →
          b w * AbelianVariety_1.sectionValue_1 (Additive.toMul (A.matrix_period_point u N M w)).left W s = a w

def geometric_differentiability_condition : Prop := period_point_open_set_condition → differential_chart_condition_1

def geometric_differential_condition : Prop :=
  period_point_open_set_condition → differential_chart_condition_1 → geometric_differential_condition_5 →
    geometric_regularity_condition

end w_arith.AbelianHeights_1
