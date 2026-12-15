module
public import P.EtaleSolution_M71087

@[expose] public section

noncomputable section

namespace w_arith.PolynomialConjugates

open Polynomial Real Module

def height_1 (q : ℤ[X]) : ℕ := q.support.sup fun i => (q.coeff i).natAbs

def transformed_binary_form (γ : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) (q : ℤ[X]) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval (fun k : Fin 2 => MvPolynomial.C (γ k 0) * MvPolynomial.X 0 +
    MvPolynomial.C (γ k 1) * MvPolynomial.X 1) (q.homogenize n)

def polynomial_pair_degree_condition (n : ℕ) (p q : ℤ[X]) : Prop :=
  ∃ γ : Matrix (Fin 2) (Fin 2) ℤ, IsUnit γ.det ∧ transformed_binary_form γ n p = q.homogenize n

def gl_equivalent_polynomial_discriminant_bound (n : ℕ) (C e : ℝ) : Prop :=
  ∀ p : ℤ[X], p.natDegree = n → p.discr ≠ 0 →
    ∃ q : ℤ[X], q.natDegree ≤ n ∧ polynomial_pair_degree_condition n p q ∧ (height_1 q : ℝ) ≤ C * |(p.discr : ℝ)| ^ e

def intermediate_field_lift_condition : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C e : ℝ, gl_equivalent_polynomial_discriminant_bound n C e

def intermediate_field_restriction_condition_1 : Prop :=
  ∃ C e : ℕ → ℕ, Computable C ∧ Computable e ∧ ∀ n : ℕ, 2 ≤ n → gl_equivalent_polynomial_discriminant_bound n (C n) (e n)

def is_root_family {K : Type} [Field K] (p : ℤ[X]) {n : ℕ} (α : Fin n → K) : Prop :=
  p.map (Int.castRingHom K) = C (p.leadingCoeff : K) * ∏ i, (X - C (α i))

def four_point_expression {K : Type} [Field K] (a b c d : K) : K := (a - c) * (b - d) / ((a - d) * (b - c))

def log_discr_bound_of_polynomial_roots : Prop :=
  ∀ (p : ℤ[X]) (n : ℕ) (L : Type) [Field L] [NumberField L] (α : Fin n → L),
    p ≠ 0 → p.discr ≠ 0 → is_root_family p α → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
      log |(NumberField.discr L : ℝ)| ≤
        finrank ℚ L * (1 + 2 * log (finrank ℚ L)) * log |(p.discr : ℝ)|

def ternary_quadratic_eval {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, c i * ‖(x : ℂ) - α i * y‖ ^ 2

def weighted_complex_quantity {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  (∑ i, c i) * (∑ i, c i * ‖α i‖ ^ 2) - (∑ i, c i * (α i).re) ^ 2

def pair_weight {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) (i j : Fin n) : ℝ :=
  c i * c j * ‖α i - α j‖ ^ 2

def weighted_complex_size {n : ℕ} (α : Fin n → ℂ) (c : Fin n → ℝ) : ℝ :=
  weighted_complex_quantity α c ^ (n * (n - 1) / 2) / ∏ i, ∏ j ∈ Finset.Ioi i, pair_weight α c i j

def dimension_scale_bound (n : ℕ) (M D : ℝ) : ℝ :=
  3 ^ n * (|D| * ((n : ℝ) ^ 2 * exp (4 * M)) ^ (n * (n - 1) / 2)) ^ (1 / ((n : ℝ) - 2))

def intermediate_field_threshold (n : ℕ) (A : ℝ) : ℝ :=
  2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * (2 + A * n.factorial * (1 + 2 * log n.factorial)))
    + 1 / ((n : ℝ) - 2)

def intermediate_field_constant (n : ℕ) (A : ℝ) : ℝ :=
  3 ^ n * (n : ℝ) ^ ((n : ℝ) * (n - 1) / (n - 2)) *
    exp (2 * n * (n - 1) / ((n : ℝ) - 2) * (n.factorial * A))

end w_arith.PolynomialConjugates
