module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open AlgebraicGeometry Topology

private lemma proper_integral_scheme_jacobson (k : Type) [Field k] (V : ProperIntegralSchemeData k) :
    JacobsonSpace V.X :=
  LocallyOfFiniteType.jacobsonSpace V.toBase

theorem number_field_extension_condition_holds_16 : exists_closed_specialization_in_open := by
  intro k _ V x U hx
  have := proper_integral_scheme_jacobson k V
  have hlc : IsLocallyClosed (closure ({x} : Set V.X) ∩ (U : Set V.X)) := by
    rw [Set.inter_comm]
    exact ⟨U, closure {x}, U.isOpen, isClosed_closure, rfl⟩
  obtain ⟨x', ⟨nonvanishing_on_closed_ball_of_frequently, hU⟩, hx'⟩ := nonempty_inter_closedPoints
    (Z := closure ({x} : Set V.X) ∩ (U : Set V.X))
    ⟨x, subset_closure (Set.mem_singleton x), hx⟩ hlc
  exact ⟨x', hU, specializes_iff_mem_closure.mpr nonvanishing_on_closed_ball_of_frequently, hx'⟩

end w_arith.V.SchemeSetting_1
