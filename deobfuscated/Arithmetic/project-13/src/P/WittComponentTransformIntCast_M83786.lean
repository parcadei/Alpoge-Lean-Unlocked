import P.FieldValuedPointCoordinateCondition_M08415

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_zero_bound

theorem witt_component_transform_int_cast (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    witt_component_transform p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end polynomial_zero_bound

theorem polynomial_zero_estimate : polynomial_zero_bound := by
  intro p _ ι _ _ dep c K _ z
  unfold residue_character integer_weight_polynomial
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [integer_witt_lift, polynomial_zero_bound.witt_component_transform_int_cast, map_intCast]

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
