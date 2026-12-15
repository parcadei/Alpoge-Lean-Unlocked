import P.IterateGrowthBounds_M33989
import P.ExistsFiniteFiberOffExceptionalSet_M91111
set_option autoImplicit false

namespace UniformPoints_1.PolynomialRelations.W
open UniformPoints_1.W (has_normalized_inverse_data E)
theorem linearized_inverse_estimate {b c : ℕ → ℕ} {p q σ : ℕ} (valuation_det_le_of_span : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : has_normalized_inverse_data 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  has_normalized_inverse_data.mul (has_normalized_inverse_data.mono valuation_det_le_of_span (by omega)) (has_normalized_inverse_data.pow (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.cont_diff_at_complex_linear_apply (cc _) (has_normalized_inverse_data.resolution_step_of_smooth (has_normalized_inverse_data.add valuation_det_le_of_span has_normalized_inverse_data.measure_singleton_eq_zero)))) has_normalized_inverse_data.measure_singleton_eq_zero)
theorem estimate_of_single_depth_weight (cmp : UniformPoints_1.W.general_type_finite_sup_condition) (rel : UniformPoints_1.W.siegel_family_number_field_valuation_condition) (exists_injective_aeval_in_adjoin : UniformPoints_1.subst_hom_valuation_extension) (midpoint_distance_sq_le : UniformPoints_1.valued_field_transfer_condition) : UniformPoints_1.W.period_tuple_condition := by
  obtain ⟨b, valuation_det_le_of_span, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => has_normalized_inverse_data.mono (linearized_inverse_estimate (valuation_det_le_of_span σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => IntegralCoordinates.uniform_points_of_component_cover exists_injective_aeval_in_adjoin midpoint_distance_sq_le le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end UniformPoints_1.PolynomialRelations.W
