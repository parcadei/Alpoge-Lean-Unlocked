module
public import P.EtaleCoordinateChart_M09024

@[expose] public section

noncomputable section
namespace w_arith.V.SchemeSetting_1
open MvPolynomial w_arith.V.EffectiveForm_1

def polynomial_valuation_condition_77 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (A : Subalgebra k K),
  A.FG → HasTrdeg_1 k K n → ringKrullDim A ≤ n

def valuation_specialization_condition_11 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (n N : ℕ) (A : Subalgebra k K) (a : Fin N → A), Algebra.adjoin k (Set.range a) = ⊤ → HasTrdeg_1 k K n →
    (∀ y : K, ∃ b s : K, b ∈ A ∧ s ∈ A ∧ s ≠ 0 ∧ y = b / s) → ∀ (m : Ideal A) [m.IsMaximal],
      IsRegularLocalRing (Localization.AtPrime m) →
        ∃ (g : Fin (N - n) → MvPolynomial (Fin N) k) (e : Fin (N - n) ↪ Fin N),
          (∀ i, aeval a (g i) = 0) ∧ aeval a (Matrix.of fun i j => pderiv (e j) (g i)).det ∉ m

def valued_polynomial_condition_2 : Prop := polynomial_valuation_condition_77 → valuation_specialization_condition_11

def polynomial_valuation_condition_79 : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n N : ℕ) (y : Fin a → K) (x : Fin N → K),
  gen (Sum.elim y x) = ⊤ → ∀ (g : Fin (N - n) → MvPolynomial (Fin N) (gen y)) (e : Fin (N - n) ↪ Fin N),
    (∀ i, aeval x (g i) = 0) → aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det ≠ 0 →
      ∃ A : EtaleCoordinateChart y n, ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → (∀ i, x i ∈ O) →
        (aeval x (Matrix.of fun i j => pderiv (e j) (g i)).det)⁻¹ ∈ O → ∀ i, A.x i ∈ O

def valuation_chart_condition_4 : Prop := valuation_specialization_condition_11 → polynomial_valuation_condition_79 → arithmetic_valuation_condition_1

end w_arith.V.SchemeSetting_1
