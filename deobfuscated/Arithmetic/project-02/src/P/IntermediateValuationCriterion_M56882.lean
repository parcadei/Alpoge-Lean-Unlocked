import P.CutOutInWeight_M09808
import P.ExistsDerivativeOfVanishing_M28418

namespace w_arith.IntermediateFieldIndependence_2.Pair

theorem intermediate_valuation_criterion_5 : cut_out_in_weight_of_norm_mean := by
  intro hA
  unfold CutOutInWeight_1
  intro L Ω _ _ _ t hB V _ _ ν W hν
  have := SubmoduleNorm.finite_dimensional_of_bounded_subspace_1 hν
  exact ⟨fun a ε hε ha hW => SubmoduleNorm.exists_derivative_of_vanishing hε ha hW,
    fun ν' a hν' hle hN => SubmoduleNorm.subspace_norm_bound_mono_1 hA hB hν hν' hle hN,
    fun a h => SubmoduleNorm.weighted_height_le_finrank_mul hA hB hν h, SubmoduleNorm.weighted_subspace_height_bot hA hB ν⟩

end w_arith.IntermediateFieldIndependence_2.Pair
