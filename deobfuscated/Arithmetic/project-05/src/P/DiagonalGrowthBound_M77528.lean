module
public import P.FgAdjoinAndIsTranscendenceBasis_M24409
public import P.PlanarRegion_M24760

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open AbcStatement_1 w_arith.V.EffectiveForm_1 IntegralPolynomialModules

section Metric

variable {α : Type} [PseudoMetricSpace α]

def bounded_polynomial_configuration {n : ℕ} (g : ℕ) (S : Set α) (p : Fin n → α) : Prop :=
  Function.Injective p ∧ (∀ i, p i ∈ S) ∧ ∀ i j, distance_condition g (p i) (p j)

def bounded_tuple_condition {n : ℕ} (b : ℕ) (T : Set α) (p : Fin n → α) : Prop :=
  ∀ z ∈ T, ∀ i, distance_condition b z (p i)

def relative_counting_condition (n g b : ℕ) (S Γ : Set α) : Prop :=
  ∀ (u : Fin n → α) (w : Fin 5 → α), bounded_polynomial_configuration g (S ∩ Γ) u → Function.Injective w →
    (∀ j, w j ∈ S \ Γ) → bounded_tuple_condition g (Set.range w) u → bounded_tuple_condition b (S ∩ Γ) u

end Metric

def planar_set_condition (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Γ = planar_region a b c) ∨
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ Γ = Metric.sphere c r

def planar_configuration_condition (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : Fin 20 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  planar_set_condition_1 S ∧ bounded_polynomial_configuration g S p ∧ ¬ Collinear ℝ {p 0, p 1, p 2}

def planar_set_line_count_condition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), planar_set_condition_1 S → ∀ a b c : ℝ,
    (a ≠ 0 ∨ b ≠ 0) → relative_counting_condition 2 g (B g) S (planar_region a b c)

def polynomial_height_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))), planar_set_condition_1 S →
    ∀ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
      relative_counting_condition 3 g (B g) S (Metric.sphere c r)

def planar_counting_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p → bounded_tuple_condition (B g) S p ∨ ∃ Γ, planar_set_condition Γ ∧
      (∃ e : Fin 3 ↪ Fin 20, ∀ k, p (e k) ∈ Γ) ∧ bounded_tuple_condition (B g) (S \ Γ) p

def uniform_coefficient_bound_1 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p → (∃ Γ, planar_set_condition Γ ∧ (S \ Γ).encard ≤ 4) ∨ bounded_tuple_condition (B g) S p

def polynomial_reduction_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p →
      (∃ Γ, planar_set_condition Γ ∧ (S \ Γ).encard ≤ 4 ∧ bounded_tuple_condition (B g) (S \ Γ) p) ∨
        bounded_tuple_condition (B g) S p

def polynomial_bound_condition_5 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p → (∃ Γ, planar_set_condition Γ ∧ (S \ Γ).encard ≤ 4) ∨ S.encard ≤ B g

def diagonal_growth_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p → ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ B g ∧
      ∀ z ∈ S, MvPolynomial.eval (fun i => z i) P = 0

def polynomial_height_bound_condition_2 (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (S : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin 20 → EuclideanSpace ℝ (Fin 2)),
    planar_configuration_condition g S p → ∀ (x : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ), 0 < ρ →
      ∃ y, Metric.ball y (ρ / (B g + 1)) ⊆ Metric.ball x ρ \ S

def polynomial_complexity_bound_condition (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P →
    (∀ i, rational_parameter_condition g (P i).1 ∧ rational_parameter_condition g (P i).2) → ∀ x y : ℚ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = t ^ 2) → Exceptional_1 (B g) ![x, y]

def uniform_planar_bound (B : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Fin 4 → ℚ × ℚ), Function.Injective P → rational_quadruple_condition P →
    (∀ i, rational_parameter_condition g (P i).1 ∧ rational_parameter_condition g (P i).2) → ∀ x y : ℝ,
      (∀ i, ∃ t : ℚ, (x - (P i).1) ^ 2 + (y - (P i).2) ^ 2 = (t : ℝ) ^ 2) →
        Exceptional_1 (B g) ![x, y]

def bounded_elimination_condition (b : ℕ) : Prop :=
  ∀ x y : ℝ, (∃ t : ℚ, x ^ 2 + y ^ 2 = (t : ℝ) ^ 2) →
    (∃ t : ℚ, (x - 1) ^ 2 + y ^ 2 = (t : ℝ) ^ 2) → (∃ t : ℚ, x ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) →
      (∃ t : ℚ, (x - 1) ^ 2 + (y - 1) ^ 2 = (t : ℝ) ^ 2) → Exceptional_1 b ![x, y]

def diagonal_growth_bound_3 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ := unimodular_lift_bound_2 (specialize_arithmetic_bound A) 12

end Corollaries_1.NumberFieldPolynomials_4
