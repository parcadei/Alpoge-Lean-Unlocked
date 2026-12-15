import Mathlib
import P.WittCoordinateLift_M28223
import P.SmallParameterValuation_M38332
import P.ExistsNonzeroMinorAndLargerVanish_M83831

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1

noncomputable section

open MvPolynomial

abbrev polynomial_family_type_3 (n k : ℕ) : Type := MvPolynomial (Fin n ⊕ Fin k) EllipticFunctionArithmetic.Alg_100

def complex_ideal_zero_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∀ F ∈ p, MvPolynomial.aeval P F = 0}

def ideal_coordinate_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ complex_ideal_zero_locus p ∧ ∀ j : Fin k, P (Sum.inr j) ≠ 0}

def complex_zero_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | ∃ Q : Fin n ⊕ Fin k → EllipticFunctionArithmetic.Alg_100, (∀ F ∈ p, MvPolynomial.eval Q F = 0) ∧
    (∀ j : Fin k, Q (Sum.inr j) ≠ 0) ∧ P = fun v => algebraMap EllipticFunctionArithmetic.Alg_100 ℂ (Q v)}

def left_coordinates {n k : ℕ} (P : Fin n ⊕ Fin k → ℂ) : Fin n → ℂ := fun i => P (Sum.inl i)

def weighted_coordinate_eval {n k : ℕ} (a : Fin k → ℤ) (P : Fin n ⊕ Fin k → ℂ) : ℂ :=
  ∏ j : Fin k, P (Sum.inr j) ^ (a j)

def is_curve_prime_avoiding_right_variables {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Prop :=
  p.IsPrime ∧ ringKrullDim (polynomial_family_type_3 n k ⧸ p) = 1 ∧ ∀ j : Fin k, MvPolynomial.X (Sum.inr j) ∉ p

def admissible_polynomial_ideal {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Prop :=
  (∀ (i : Fin n) (c : ℂ), EllipticFunctionArithmetic.IsCM_1 c → ∃ P ∈ complex_zero_locus p, P (Sum.inl i) ≠ c) ∧
  (∀ (i i' : Fin n) (N : ℕ), i ≠ i' → ∃ P ∈ complex_zero_locus p, ¬ EllipticFunctionArithmetic.complex_polynomial_relation N (P (Sum.inl i)) (P (Sum.inl i'))) ∧
  ∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ complex_zero_locus p, weighted_coordinate_eval a P ≠ 1

def ideal_specialization_condition_1 {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) (a : Fin k → ℤ) : Prop :=
  ∃ c : ℂ, ∀ P ∈ complex_zero_locus p, weighted_coordinate_eval a P = c

def double_relation_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ complex_ideal_zero_locus p ∧ ∃ i i' i₂ i₂' : Fin n, s(i, i') ≠ s(i₂, i₂') ∧
    EllipticFunctionArithmetic.valuation_sequence_condition_2 (left_coordinates P) i i' ∧ EllipticFunctionArithmetic.valuation_sequence_condition_2 (left_coordinates P) i₂ i₂'}

def ideal_solution_locus {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_coordinate_locus p ∧ (∃ i i' : Fin n, EllipticFunctionArithmetic.valuation_sequence_condition_2 (left_coordinates P) i i') ∧
    ∃ a : Fin k → ℤ, a ≠ 0 ∧ weighted_coordinate_eval a P = 1}

def ideal_zero_locus_1 {n k : ℕ} (p : Ideal (polynomial_family_type_3 n k)) : Set (Fin n ⊕ Fin k → ℂ) :=
  {P | P ∈ ideal_coordinate_locus p ∧ ∃ a a' : Fin k → ℤ, LinearIndependent ℤ ![a, a'] ∧
    weighted_coordinate_eval a P = 1 ∧ weighted_coordinate_eval a' P = 1}

def intertwining_condition : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → admissible_polynomial_ideal p → (double_relation_locus p).Finite

def ReducedPeriodMatrixBounds : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → admissible_polynomial_ideal p → (ideal_solution_locus p).Finite

def configuration_permutation_subgroup : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ complex_zero_locus p, weighted_coordinate_eval a P ≠ 1) →
    (∃ j₀ : Fin k, ∀ a : Fin k → ℤ, a ≠ 0 → a j₀ = 0 → ¬ ideal_specialization_condition_1 p a) → (ideal_zero_locus_1 p).Finite

def polynomial_pair_condition_2 : Prop :=
  ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p →
    (∀ a : Fin k → ℤ, a ≠ 0 → ∃ P ∈ complex_zero_locus p, weighted_coordinate_eval a P ≠ 1) → (ideal_zero_locus_1 p).Finite

def polynomial_pair_bound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B →
    ∀ (n k : ℕ) (p : Ideal (polynomial_family_type_3 n k)), is_curve_prime_avoiding_right_variables p → admissible_polynomial_ideal p → (ideal_zero_locus_1 p).Finite →
      (double_relation_locus p ∪ ideal_solution_locus p ∪ ideal_zero_locus_1 p).Finite

end

end AnalyticFieldExtensions_1
