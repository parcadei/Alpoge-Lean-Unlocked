import P.IsSmoothForm_M22210
import P.Bounded_M51105

namespace w_arith.PolynomialLinearAlgebra_1

def mordell_bound_1 (n : ℕ) : ℕ → ℕ := V.EffectiveForm_1.jump_1^[n] fun b => ack (4 * b + 21) (b + 5)

def mordell_growth_condition : Prop := Computable (mordell_bound_1 22) ∧
  ∀ s g : ℕ, 0 < g → g ≤ s → sharp_mordell_bound_3 g s (1 / (s + 1)) (mordell_bound_1 22 s)

def sharp_mordell_bound_7 : Prop := Computable (mordell_bound_1 23) ∧
  ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → smooth_plane_curve_height_bound δ s (1 / (s + 1)) (mordell_bound_1 23 s)

end w_arith.PolynomialLinearAlgebra_1
