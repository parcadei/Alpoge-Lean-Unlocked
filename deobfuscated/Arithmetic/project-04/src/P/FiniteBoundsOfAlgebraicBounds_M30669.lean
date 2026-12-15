import P.OrthogonalTripotentDecomposition_M32657
import P.AlgebraicIndependentOfAdjoinEqTop_M58644
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData

theorem finite_bounds_of_algebraic_bounds (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) : UniformBounds_1.valuation_minimality_under_restriction := by
  intro k Ω R _ _ _ _ _ _ _ _ fg τ κ _ _ _ _ t u O i tt exists_monic_division_degree_bound
  have := (dvd_of_frequently_pow_dvd k R fg (τ ⊕ κ) O u i exists_monic_division_degree_bound).1.1
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨s, hs⟩ := not_forall.1 n
  exact discrete_valuation_parameter_condition O tt exists_monic_division_degree_bound.1 exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 s hs _ rfl

end UniformBounds_1.ValuationMatrixData
