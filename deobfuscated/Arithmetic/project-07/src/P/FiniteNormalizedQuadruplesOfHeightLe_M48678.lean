module
public import P.NumberRingIdealFactorizationCondition_M07829
public import P.NatDegreeLeOfMem_M68805

@[expose] public section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Module

theorem finite_normalized_quadruples_of_height_le : dedekind_field_condition := by
  intro d J
  obtain ⟨k, hk⟩ := w_arith.V.Bounded_1.number_field_integrality_criterion_2 d J
  refine ⟨k, fun F _ _ hF => ?_⟩
  obtain ⟨hfin, hcard⟩ := hk F hF
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hcard

end w_arith.uniform_boundedness_of_preperiodic_points
