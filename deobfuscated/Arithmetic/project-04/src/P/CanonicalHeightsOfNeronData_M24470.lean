import P.IterateGrowthBounds_M33989
import P.Value_M31108
set_option autoImplicit false

namespace UniformPoints_1.ValuationIntegrality_2.W

theorem canonical_heights_of_neron_data : UniformPoints_1.W.filtered_model_lift_of_affine_height_bounds := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7⟩ := exists_finite_critical_value_cover d Δ m e
  refine ⟨f, S, N, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end UniformPoints_1.ValuationIntegrality_2.W
