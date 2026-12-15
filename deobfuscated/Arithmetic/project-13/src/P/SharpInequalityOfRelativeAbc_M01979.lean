import P.SharpInequalityAllDegrees_M66801
import P.RelativeAt_M29007

namespace w_arith.FixedDegree_1
open AbcStatement_1 NumberField

def AbcRelativeFixedDegree_1 : Prop := ∀ r n : ℕ,
  RelativeForm_1.RelativeAt_1 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def SharpInequalityFixedDegree_1 : Prop := ∀ d n : ℕ, SharpInequalityAt_1 d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

theorem sharp_inequality_of_relative_abc (h : AbcRelativeFixedDegree_1) : SharpInequalityFixedDegree_1 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this

end w_arith.FixedDegree_1
