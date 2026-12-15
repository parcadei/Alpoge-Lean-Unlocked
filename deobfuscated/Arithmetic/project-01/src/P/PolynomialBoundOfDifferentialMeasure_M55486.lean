import P.EtaleSolutionProductRatio_M43977
import P.HeightBoundOfValuationBounds_M76646
set_option autoImplicit false

namespace UniformBounds_1.ValuationMatrixData

theorem polynomial_bound_of_differential_measure (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (eta : UniformBounds_1.differential_measure_bound_by_function) : UniformBounds_1.uniform_multiplier_for_span_power := fun N B m =>
  ⟨_, fun _ _ _ _ _ _ _ _ _ _ _ _ f ξ => polynomial_relation_of_generators exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f eta (N := N) (B := B) (m := m) (a := 2 * N * m) rfl rfl ξ⟩

end UniformBounds_1.ValuationMatrixData
