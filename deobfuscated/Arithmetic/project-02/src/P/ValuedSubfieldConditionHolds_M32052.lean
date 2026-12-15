import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem valued_subfield_condition_holds_1 : valued_subfield_condition_20 := by
  intro K _ _ V
  refine ⟨fun D => SaturatedSiegelFamilyData.exists_witt_coefficients_of_support_bound D V, fun D u h => ⟨SaturatedSiegelFamilyData.general_position_ne_zero h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [SaturatedSiegelFamilyData.general_position_iff] at *
  · rw [SaturatedSiegelFamilyData.vanishing_bound_neg, map_inv₀, h]
  · rw [h]
  · rw [SaturatedSiegelFamilyData.vanishing_bound_add, SaturatedSiegelFamilyData.vanishing_bound_sub, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [SaturatedSiegelFamilyData.vanishing_bound_nsmul, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => SaturatedSiegelFamilyData.eq_of_pow_eq_pow hn.ne' h⟩
  · rw [SaturatedSiegelFamilyData.valuation_bound_eq_sup hs]

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
