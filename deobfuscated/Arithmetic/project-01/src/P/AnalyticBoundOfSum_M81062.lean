import P.NumberFieldCoordinateConditions_M25323
import P.CoordinateFieldConditionMatrix_M57991
set_option autoImplicit false

namespace ValuedFieldExtensions_3.valuation_tuple_relation
theorem analytic_bound_of_sum (k : Type) [Field k] [CharZero k] : projection_growth_bound k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (DifferentialGeneratingSystem.J.valuation_transcendence_basis_derivations (DifferentialGeneratingSystem.coordinate_field_condition_matrix k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end ValuedFieldExtensions_3.valuation_tuple_relation
