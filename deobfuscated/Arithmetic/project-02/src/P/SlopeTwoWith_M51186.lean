import P.InequalityFixedDegree_M46991

namespace w_arith.Flat
open NumberField Module

def AllFieldsAt_1 (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  AbcStatement_1.ht x ≤ A * AbcStatement_1.logarithmicRadical_1 x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWith_1 (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAt_1 (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWith_1 (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAt_1 (1 + 1 / (t + 1)) (B t) (C t) (E t)

end w_arith.Flat
