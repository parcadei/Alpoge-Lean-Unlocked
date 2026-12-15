module
public import P.MatrixEvaluationCondition_M33182

@[expose] public section

noncomputable section

namespace w_arith.PolynomialConjugates

open Polynomial Real ComplexConjugate

def complex_polynomial_condition_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℤ[X]) (n : ℕ) (α : Fin n → K), p.natDegree = n →
    p.discr ≠ 0 → is_root_family p α → Function.Injective α

def complex_polynomial_condition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ), p ≠ 0 → is_root_family p α → Function.Injective α →
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α (σ i) = conj (α i)

def complex_polynomial_bound_1 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (M : ℝ), 3 ≤ n → 0 ≤ M →
    Function.Injective α → (∀ i, α (σ i) = conj (α i)) →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖four_point_expression (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ (c : Fin n → ℝ) (s : ℝ), 0 < s ∧ (∀ i, 0 < c i) ∧ (∀ i, c (σ i) = c i) ∧
      ∀ i j, i ≠ j → exp (-2 * M) ≤ s * pair_weight α c i j ∧ s * pair_weight α c i j ≤ exp (2 * M)

def complex_polynomial_criterion_1 : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) (E : ℝ),
    (∀ i, α (σ i) = conj (α i)) → (∀ i, 0 < c i) → (∀ i, c (σ i) = c i) → 0 ≤ E →
      (∀ i j, i ≠ j → pair_weight α c i j ≤ E) → weighted_complex_quantity α c ≤ (n : ℝ) ^ 2 * E

def complex_root_condition : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (α : Fin n → ℂ) (M : ℝ), 3 ≤ n → p.natDegree = n → p.discr ≠ 0 →
    is_root_family p α → 0 ≤ M →
    (∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ‖four_point_expression (α i) (α j) (α k) (α l)‖ ≤ exp M) →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ polynomial_pair_degree_condition n p q ∧ (height_1 q : ℝ) ≤ dimension_scale_bound n M p.discr

def complex_polynomial_condition_1 : Prop :=
  polynomial_matrix_condition_20 → complex_polynomial_condition_3 → complex_polynomial_condition → complex_polynomial_bound_1 → complex_polynomial_criterion_1 → matrix_evaluation_condition →
    complex_root_condition

end w_arith.PolynomialConjugates
