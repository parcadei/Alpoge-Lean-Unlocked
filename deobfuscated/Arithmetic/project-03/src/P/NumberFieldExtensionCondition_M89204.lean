module
public import P.NumberFieldCondition_M96688

@[expose] public section

namespace AbcStatement_1

open NumberField Module

def number_field_extension_condition_112 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.is_regular_differential m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.CoordinateSubalgebra f, ∀ (d : ℕ) (Δ B : ℝ), ∃ k : ℕ, ∀ (F : Type) [Field F] [NumberField F],
      finrank ℚ F = d → |(discr F : ℝ)| ≤ Δ →
      {φ : U.A →ₐ[ℚ] F | P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) ≤ B}.Finite ∧
      {φ : U.A →ₐ[ℚ] F | P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) ≤ B}.ncard ≤ k

end AbcStatement_1
