import P.ReflectedPolynomialDerivationBound_M68923
import P.AevalIsHomogeneousOfWeight_M30010

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

theorem finite_field_criterion_4 : number_field_absolute_value_condition_26 := by
  intro F τ _ Λ s z q y b a
  classical
  unfold reflected_polynomial_derivation_bound
  convert AmpleCotangent_1.PolynomialHeights.aeval_is_homogeneous_of_weight (s.homogeneous (a, b)) _ ?_
  rintro (l | l)
  · exact isHomogeneous_C _ _
  · simp only [Sum.elim_inr]
    rw [← zero_add 1]
    refine IsHomogeneous.mul ?_ (IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X _ _)
    split_ifs
    · exact isHomogeneous_C _ _
    · simpa using isHomogeneous_one (Fin q) F

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
