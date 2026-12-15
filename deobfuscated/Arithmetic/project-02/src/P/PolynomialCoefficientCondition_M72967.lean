import P.MultiplicativeMajorantFamily_M44278

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1

open Module NumberField IsDedekindDomain SmoothCurve_1

def polynomial_coefficient_condition_15 : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →
  bogomolov_miyaoka_yau_bound g d ε (A (g, d, n))

def bogomolov_miyaoka_yau_condition_2 : Prop := ∃ A : ℕ × ℕ → ℕ, Computable A ∧ ∀ (g d m : ℕ) (F : Type) [Field F] [NumberField F]
  (C : SmoothCurve_1 F), 2 ≤ g → finrank ℚ F ≤ d → C.prime_matrix_condition_of_siegel_geometry = g → 3 * (2 * g + 1) < m ^ 2 * (g - 1) →
  (∀ l, exists_fixed_tripotent_of_idempotent C l ≠ 0 → bogomolov_miyaoka_yau_bound_1 C l m) → {l | exists_fixed_tripotent_of_idempotent C l ≠ 0}.Finite ∧
    ∑ᶠ (l) (_ : exists_fixed_tripotent_of_idempotent C l ≠ 0), Real.log (Ideal.absNorm l.asIdeal) ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1) ∧
    ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), Irreducible G ∧ QuadraticAlgebraPresentation (8 * g - 8) z G ∧
      bivariate_height_1 G ≤ A (g, d) * (Real.log |(discr F : ℝ)| + 1)

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
