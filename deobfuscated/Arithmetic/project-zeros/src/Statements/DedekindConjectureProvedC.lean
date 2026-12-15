import Statements.DedekindConjecture
import P.DedekindExtensionConditionHolds_M72031

set_option autoImplicit false

namespace DedekindConjectureProofC

theorem statement_proved_2 : DedekindConjecture.Quotient := by
  first
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_field_condition_holds_11 k K
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | (intro k K _ _ _ _ _
     obtain ⟨g, hg, h⟩ := ExtendedRiemannHypothesis_1.BasicData_1.dedekind_field_condition_holds_11 K k
     refine ⟨g, hg, fun s hs => ?_⟩
     have e := h s hs
     first
        | exact e
        | exact e.symm
        | linear_combination e
        | linear_combination -e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e
        | simpa [mul_comm, mul_left_comm, mul_assoc] using e.symm)
  | exact ExtendedRiemannHypothesis_1.BasicData_1.dedekind_field_condition_holds_11

end DedekindConjectureProofC
