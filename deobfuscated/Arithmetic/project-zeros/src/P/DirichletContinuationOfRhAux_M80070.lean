module

public import P.PrimitiveZeroReEqHalf_M02609
public import P.PrimitiveLfunctionZeroOfZero_M85468
public import P.FiniteEulerProductNeZero_M74067

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

theorem dirichlet_continuation_of_rh_aux (hH : dirichlet_continuation) (h_loc_1282 : RiemannHypothesis) :
    dirichlet_continuation_condition := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by
    rintro rfl
    simp at h1
  have hz' : χ.primitiveCharacter.LFunction s = 0 :=
    primitive_lfunction_zero_of_zero χ h0 hs1 hz
  by_cases hc : χ.conductor = 1
  · have bounded_field_representation_one : χ.primitiveCharacter = 1 := DirichletCharacter.level_one' _ hc
    rw [bounded_field_representation_one] at hz'
    exact trivial_character_zero_re h_loc_1282 χ.conductor h0 h1 hz'
  · exact primitive_zero_re_eq_half hH (DirichletCharacter.primitiveCharacter_isPrimitive χ) hc
      h0 h1 hz'

end com_125.InvariantPolynomialCorrespondence
