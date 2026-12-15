import P.IterateGrowthBounds_M33989
import P.OneLeLocalHeight_M63047

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationIndices.W
open UniformPoints_1.W

theorem analytic_estimate_of_homogeneous_cone (exists_theta_approximation : UniformPoints_1.W.successor_growth_step) : UniformPoints_1.W.valued_field_extension_condition := by
  unfold UniformPoints_1.W.valued_field_extension_condition UniformPoints_1.W.directional_polynomial_function_condition
  refine ⟨fun s => AdicFiberLiftingHypotheses 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : has_normalized_inverse_data 7 1 s (5 * s + 1) := has_normalized_inverse_data.sq_le_sum_norm_pow_sq (by have := le_adic_fiber_bound (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (has_normalized_inverse_data.iterated_finite_family_bound (k := 6) le_rfl (has_normalized_inverse_data.measure_singleton_eq_zero (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact dependent_over_set_mono_1 (dependence_of_adic_fiber_lifting exists_theta_approximation n s) (adic_fiber_bound_mono le_rfl (by omega) le_rfl)
    · exact dependent_of_card_lt_dimension (by omega)

end UniformPoints_1.ValuationIndices.W
