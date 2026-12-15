import P.UniformSectionFrameBounds_M00167

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Height Module

def tangent_log_height_inequality (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, Adj_101 Ω → is_etale_polynomial_presentation i y (theta_coefficient N Ω) → is_etale_polynomial_presentation i x (exi_109 N Ω a) →
    is_etale_polynomial_presentation i w (tangent_1 N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def rational_matrix_bound_3 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * matrix_dimension_bound_1 g ≤ N → 4 ∣ N → tangent_log_height_inequality g N (c g N)

end NumberFieldEmbeddings_1
