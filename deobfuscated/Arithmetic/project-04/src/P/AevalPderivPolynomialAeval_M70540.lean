import P.OrthogonalTripotentDecomposition_M32657
import P.AlgebraicIndependentOfAdjoinEqTop_M58644
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData
open IntermediateField Set

theorem aev_100 (eta : UniformBounds_1.differential_measure_bound_by_function) (derivation_of_leibniz_1 : UniformBounds_1.theta_integrality_condition) : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode := by
  intro k K _ _ _ _ fg σ _ _ O u i δ exists_monic_division_degree_bound un valuation_specialization_of_integral_generator
  obtain ⟨θ, χ, top, exists_unique_adic_variable_lift⟩ := (derivation_of_leibniz_1 k K fg σ O u i exists_monic_division_degree_bound).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ exists_unique_adic_variable_lift (by
    rintro _ ⟨a, rfl⟩ o
    exact completion_limit_of_lie_relations exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 un.1 δ (fun c => valuation_specialization_of_integral_generator _ (Or.inl ⟨c, rfl⟩) (mem_valuation_subring_of_is_algebraic exists_monic_division_degree_bound.2.2 c))
      (fun j => valuation_specialization_of_integral_generator _ (Or.inr ⟨j, rfl⟩) (mem_of_valuation_eq_one exists_monic_division_degree_bound.2.1 exists_monic_division_degree_bound.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end UniformBounds_1.ValuationMatrixData
