module
public import P.EtaleSolution_M71087

@[expose] public section

namespace AbcStatement_1

open NumberField Real Module

def SharpInequalityAt_1 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical_1 x + log |(discr F : ℝ)| / d) + C

def abc_field_inequality : Prop := ∀ ε > 0, ∀ d, ∃ C, SharpInequalityAt_1 d ε C

def field_abc_bound : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, SharpInequalityAt_1 d (1 / (n + 1)) (C d n)

end AbcStatement_1
