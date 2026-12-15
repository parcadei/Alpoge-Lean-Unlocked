module
public import P.NumberFieldCondition_M96688

@[expose] public section

namespace AbcStatement_1

open NumberField Height Module

def coordinate_log_height_of_independent_ratios : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.is_regular_differential m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ (U : P.CoordinateSubalgebra f) (c : ℝ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
        logHeight (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) / d ≤
          c * P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) + C * (1 + Real.log |(discr F : ℝ)|)

end AbcStatement_1
