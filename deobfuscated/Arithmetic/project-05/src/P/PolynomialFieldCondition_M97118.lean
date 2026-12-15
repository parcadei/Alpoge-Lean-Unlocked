module

public import P.BoundedProjectiveMap_M62262
public import P.FiniteCoordinateEstimate_M49423

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial ProjectiveLineMap ridout_form_condition

theorem polynomial_field_condition_3 : binary_auxiliary_specialization_ne_zero := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := coprime_auxiliary_iterate f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : exists_nonzero_integer_specialization (f.iterate_forms i 0) = Polynomial.C β * exists_nonzero_integer_specialization (f.iterate_forms i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [exists_nonzero_integer_specialization, binary_auxiliary_polynomial_1, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.iterate_forms i 1) = 0 := by
    rw [← coeff_specialization_eq_eval (iterate_forms_homogeneous f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.iterate_forms i 0) = 0 := by
    rw [← coeff_specialization_eq_eval (iterate_forms_homogeneous f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.iterate_apply_ne_zero hx i
  rw [finite_coordinate_estimate_1]
  funext e
  fin_cases e <;> simp [h0, h1]

end Corollaries_1.NumberFieldPolynomials_4
