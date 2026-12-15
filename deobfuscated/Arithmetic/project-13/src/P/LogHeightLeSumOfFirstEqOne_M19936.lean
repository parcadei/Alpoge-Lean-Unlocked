import P.ExistsChartForParameterFiber_M79781

section

namespace w_arith.V.Bounded_1

open AbcStatement_1 NumberField Height MvPolynomial Module

def number_field_subextension_condition_7 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def log_height_le_sum_of_first_eq_one : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

end w_arith.V.Bounded_1
