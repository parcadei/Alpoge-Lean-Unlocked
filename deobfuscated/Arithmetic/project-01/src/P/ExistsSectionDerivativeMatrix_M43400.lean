import Mathlib

namespace E291425
open MvPolynomial
noncomputable section

abbrev base_field : Type := AlgebraicClosure ℚ

structure ProjectiveEndomorphismData (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) base_field
  homogeneous : ∀ i, (F i).IsHomogeneous d
  common_zero_eq_zero : ∀ y : Fin (N + 1) → base_field, (∀ i, eval y (F i) = 0) → y = 0

variable {N d : ℕ}

def ProjectiveEndomorphismData.theta_bound_of_reduced_periods (f : ProjectiveEndomorphismData N d) (x : Fin (N + 1) → base_field) (n : ℕ) : Fin (N + 1) → base_field :=
  (fun y i => eval y (f.F i))^[n] x

def ProjectiveEndomorphismData.exists_section_derivative_matrix (f : ProjectiveEndomorphismData N d) : MvPolynomial (Fin (N + 1)) base_field := (Matrix.of fun i j => pderiv j (f.F i)).det

def ProjectiveEndomorphismData.polynomial_degree_set (f : ProjectiveEndomorphismData N d) (x : Fin (N + 1) → base_field) (W : Set (MvPolynomial (Fin (N + 1)) base_field)) : Set ℕ :=
  {n | ∀ A ∈ W, eval (f.theta_bound_of_reduced_periods x n) A = 0}

def polynomial_family_admissible (W : Set (MvPolynomial (Fin (N + 1)) base_field)) : Prop := ∀ A ∈ W, ∃ m, A.IsHomogeneous m

def trdeg_le_one_of_normalized_common_zero (W : Set (MvPolynomial (Fin (N + 1)) base_field)) : Prop :=
  ∀ (L : Type) [Field L] [Algebra base_field L] (y : Fin (N + 1) → L) (b : Fin (N + 1)), y b = 1 →
    (∀ A ∈ W, aeval y A = 0) → Algebra.trdeg base_field (IntermediateField.adjoin base_field (Set.range y)) ≤ 1

def admissible_specialization_degrees (S : Set ℕ) : Prop := ∃ T : Finset (ℕ × ℕ), S = {n | ∃ p ∈ T, ∃ j, n = p.1 + p.2 * j}

def GaloisEquivariantPlaneData : Prop := ∀ (d : ℕ) (f : ProjectiveEndomorphismData 2 d), 2 ≤ d → ∀ x : Fin 3 → base_field, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin 3) base_field), polynomial_family_admissible W → admissible_specialization_degrees (f.polynomial_degree_set x W)

def Curves_1 : Prop := ∀ (N d : ℕ) (f : ProjectiveEndomorphismData N d), 2 ≤ d → ∀ x : Fin (N + 1) → base_field, x ≠ 0 →
  (f.polynomial_degree_set x {f.exists_section_derivative_matrix}).Finite → ∀ W : Set (MvPolynomial (Fin (N + 1)) base_field), polynomial_family_admissible W → trdeg_le_one_of_normalized_common_zero W →
    admissible_specialization_degrees (f.polynomial_degree_set x W)

end
end E291425
