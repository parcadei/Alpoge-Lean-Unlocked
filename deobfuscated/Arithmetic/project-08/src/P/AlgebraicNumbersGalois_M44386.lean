module
public import P.LocalLogBounds_M04352
public import Mathlib.FieldTheory.Galois.Infinite

public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

private theorem algebraic_numbers_galois : IsGalois ℚ Algebraic_1 :=
  isGalois_iff.mpr ⟨IsAlgClosure.separable ℚ Algebraic_1, IsAlgClosure.normal ℚ Algebraic_1⟩

theorem galois_intermediate_field_integrality : intermediate_polynomial_hypothesis_2 := by
  intro L x hx
  have := algebraic_numbers_galois
  rw [← InfiniteGalois.fixedField_fixingSubgroup L]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr hx

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
