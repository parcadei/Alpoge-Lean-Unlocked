import P.FieldValuedPointCoordinateCondition_M08415
import P.ExistsBoundedMonomialRepresentation_M39887

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.PolynomialExponents MvPolynomial

theorem polynomial_atlas_condition_holds_4 : polynomial_atlas_condition_14 := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [frobenius_scaling_specialization, Algebra.algebraMap_self, RingHom.id_apply]
  refine witt_eval_congr (fun k hk => ?_) x
  rw [WittVector.map_coeff, frobenius_scaling_coeff hp l i hk, RingHom.coe_coe, map_pow, ev_variable, witt_component_transform,
    witt_frobenius_iterate_coefficient hp]
  rfl

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
