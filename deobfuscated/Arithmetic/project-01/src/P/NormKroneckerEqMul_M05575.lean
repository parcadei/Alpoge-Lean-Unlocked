import P.OrthogonalTripotentDecomposition_M32657
import P.ExistsColumnChoiceForDetProduct_M48928
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData

theorem norm_kronecker_eq_mul : UniformBounds_1.multivariate_polynomial_condition_14 := by
  intro k K _ _ _ _ ι κ _ _ z x a
  refine exists_ne_zero_and_nat_for_all_valuations (ht z) (fun O => le_max_left _ _) (fun O s m => ?_) a
  obtain ⟨b, rfl⟩ := m
  exact le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ b))

end UniformBounds_1.ValuationMatrixData
