import Mathlib
import P.CompareCompatibleMatrixImages_M70059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace differential_continuity_condition_7

noncomputable section

def coordinate_field_variable {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin a → ℂ := fun i => P (Fin.castAdd n i)

def pri_110 {a n : ℕ} (P : Fin (a + n) → ℂ) : Fin n → ℂ := fun j => P (Fin.natAdd a j)

def Sub (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Prop :=
  q.IsPrime ∧ ∀ j : Fin n, MvPolynomial.X (Fin.natAdd a j) ∉ q

def affine_zero_locus (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : Set (Fin (a + n) → ℂ) :=
  {P | P ∈ EllipticFunctionArithmetic.complex_zero_locus_of_ideal q ∧ ∀ j : Fin n, pri_110 P j ≠ 0}

def local_derivation_defect (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)) : ℤ :=
  ((sInf {r : ℕ | AnalyticFieldExtensions_1.complex_dimension_condition (coordinate_field_variable '' affine_zero_locus a n q) r} : ℕ) : ℤ) +
    ((n : ℤ) - (differentiable_map_condition_3.locus_dimension (pri_110 '' affine_zero_locus a n q) : ℤ)) - (AnalyticFieldExtensions_1.polynomial_ideal_complexity q : ℤ)

def coordinate_field_polynomial_system_condition : Prop :=
  differentiable_map_condition_3.affine_height_ratio_bound → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p → ∀ e : ℤ,
    ∃ Qs : Finset (Ideal (MvPolynomial (Fin (a + n)) ℂ)),
      (∀ q ∈ Qs, Sub a n q ∧ p ≤ q ∧ local_derivation_defect a n q < e) ∧
        ∀ q, Sub a n q → p ≤ q → local_derivation_defect a n q < e → ∃ q' ∈ Qs, q' ≤ q

def coordinate_field_polynomial_solution_condition : Prop :=
  differentiable_map_condition_3.affine_height_ratio_bound → ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    {q | Sub a n q ∧ p ≤ q ∧ ∀ q', Sub a n q' → p ≤ q' → q' < q → local_derivation_defect a n q < local_derivation_defect a n q'}.Finite

theorem sub_bot_1 (a n : ℕ) : Sub a n ⊥ :=
  ⟨Ideal.isPrime_bot, fun _ h => MvPolynomial.X_ne_zero _ (Ideal.mem_bot.1 h)⟩

end

end differential_continuity_condition_7
