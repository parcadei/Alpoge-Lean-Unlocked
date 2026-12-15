module
public import P.DeterminantCongruence_M53808

@[expose] public section

namespace w_arith.uniform_boundedness_of_preperiodic_points

theorem dedekind_number_field_condition_holds_3 : dedekind_number_field_condition_22 := by
  intro F _ _ θ h
  exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).mpr
    fun σ τ hστ => h σ τ hστ

end w_arith.uniform_boundedness_of_preperiodic_points
