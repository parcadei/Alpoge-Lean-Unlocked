module
public import P.BivariateLift_M08967

@[expose] public section

namespace w_arith.FinitePolynomialEstimates
open NumberField

theorem number_field_extension_criterion_12 : uniform_number_field_condition_3 := by
  intro F _ _ g
  unfold bivariate_lift
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end w_arith.FinitePolynomialEstimates
