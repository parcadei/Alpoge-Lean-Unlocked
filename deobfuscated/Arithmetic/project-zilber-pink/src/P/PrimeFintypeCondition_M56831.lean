import P.FieldValuedPointCoordinateCondition_M08415

namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExpansion MvPolynomial

theorem prime_fintype_condition : constant_coeff_residue_character_eq_one := by
  intro p _ ι _ dep c K _ y hc
  rw [residue_character, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_witt_coordinate_eval_1, constantCoeff_X, witt_coordinate_eval_zero_2 hc]

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
