import P.IterateGrowthBounds_M33989
import P.HeightBoundOfValuationBounds_M76646
import P.BlockMemLieAlgebraIff_M63292

set_option autoImplicit false
namespace UniformPoints_1.ArithmeticFunctionFamilies.W
open UniformPoints_1.W UniformPoints_1.FilteredSubspaces
theorem diagonal_bound_le_growth (s : ℕ) : block_mem_lie_algebra_iff s s s ≤ E (100 ^ 1) s := by
  unfold block_mem_lie_algebra_iff
  exact has_normalized_inverse_data.mono (j := 14) (.add (.mul (.add (.mul .measure_singleton_eq_zero (.add (.add (.mul (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero) (.mul (.mul .exists_exponential_counting_parameters .measure_singleton_eq_zero) .measure_singleton_eq_zero))
    (.mul (.resolution_step_of_smooth (.mul (.mul .measure_singleton_eq_zero (.mul .measure_singleton_eq_zero (.add .measure_singleton_eq_zero .measure_singleton_eq_zero))) .measure_singleton_eq_zero)) .measure_singleton_eq_zero)) (.mul .measure_singleton_eq_zero .measure_singleton_eq_zero))) (.mul .measure_singleton_eq_zero (.mul .measure_singleton_eq_zero (.add .measure_singleton_eq_zero .measure_singleton_eq_zero)))) .measure_singleton_eq_zero) (.mul (.resolution_step_of_smooth .measure_singleton_eq_zero) .measure_singleton_eq_zero))
theorem uniform_points_of_measure_bound (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (eta : UniformBounds_1.differential_measure_bound_by_function) : UniformPoints_1.W.number_field_polynomial_bound_16 := by
  refine ⟨fun s => block_mem_lie_algebra_iff s s s, diagonal_bound_le_growth, fun σ N a m b => ?_⟩
  intro k K _ _ _ _ _ κ _ _ y D f ξ p q r
  obtain ⟨d, d0, h⟩ := UniformBounds_1.ValuationMatrixData.polynomial_relation_of_generators exists_homogeneous_of_bounded_polynomial exists_monic_division_degree_bound f eta (N := N) (B := σ) (m := m) (a := 2 * N * m) rfl rfl ξ p q r
  exact ⟨d, d0, fun g u => span_power_inclusion _ a b (h g u)⟩
end UniformPoints_1.ArithmeticFunctionFamilies.W
