import P.IterateGrowthBounds_M33989
import P.IsIntegralOfPrimeLocalTests_M82018

set_option autoImplicit false
namespace UniformPoints_1.IntegralExtension_7.W
open IntermediateField Set

theorem geometric_reduction_of_scalar_tower (eta : UniformBounds_1.differential_measure_bound_by_function) (uniform_points_polynomial_bound_3 : UniformPoints_1.valuation_extension_condition_170) : UniformPoints_1.W.exists_period_isogeny_test_polynomial := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, adjoint_relation_of_local_coordinates, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine prime_specialization_of_uniformizer uniform_points_polynomial_bound_3 hz.1 hs eta top' T hT adjoint_relation_of_local_coordinates fun τ m => ?_
  obtain ⟨φ, base_change_morphism, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, base_change_morphism, fun O o => (le_mul_of_one_le_right' (UniformBounds_1.one_le_height _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (UniformBounds_1.log_height_le_of_comparison ![τ] O 0)
end UniformPoints_1.IntegralExtension_7.W
