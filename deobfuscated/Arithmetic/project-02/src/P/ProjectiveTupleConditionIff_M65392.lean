import P.ExistsColumnChoiceForDetProduct_M90629
import P.PointTransferHypotheses_M36082

open w_arith.V.SchemeSetting_1

namespace w_arith.ValuedFieldExtensions_1

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K}

def GradedEquationFamily.transform_graded_equations (Δ : GradedEquationFamily X) : dyadic_derivation_condition.GradedEquationFamily X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.trace_constant_pos, Δ.homogeneous, Δ.proper⟩

theorem GradedEquationFamily.projective_tuple_condition_iff (Δ : GradedEquationFamily X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.projective_tuple_condition_1 m τ f ↔ Δ.transform_graded_equations.projective_tuple_condition_1 m τ f := Iff.rfl

end w_arith.ValuedFieldExtensions_1
