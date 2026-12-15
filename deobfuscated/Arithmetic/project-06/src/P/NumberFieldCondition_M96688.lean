module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

namespace AbcStatement_1

open NumberField

def number_field_condition_4 : Prop :=
  ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.is_regular_differential m 0 (f i)) →
    AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
    ∃ U : P.CoordinateSubalgebra f, ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
      {φ : U.A →ₐ[ℚ] F | P.projective_height_1 (fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩) ≤ B}.Finite

end AbcStatement_1
