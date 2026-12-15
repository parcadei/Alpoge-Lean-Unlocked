import P.IntegralValuationPresentation_M93984
import P.ValuationEvalDegreeBound_M85223
import P.ExistsLogHeightBoundAeval_M87784
import P.IsIntegralOfPrimeLocalTests_M07877
set_option autoImplicit false

namespace ProjectiveVarieties_1.B
open MvPolynomial
theorem dedekind_number_field_condition_holds_6 : dedekind_number_field_condition_10 := by
  refine ⟨fun K _ _ p τ z h => ?_, fun F _ _ w b h => (mul_le_mul_of_nonneg_right (E291425.finite_place_le_inv_of_lt_one w h) (Nat.cast_nonneg _)).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans (E291425.one_lt_finite_place_scale w)).ne')⟩
  obtain ⟨a, b, n, rfl⟩ := polynomial_identity_property_1.valuation_eval_degree_bound h
  obtain ⟨c, hc⟩ := ProjectiveVarieties_1.NumberFieldSubextensions.exi_115 (map (algebraMap ℤ ℚ) a)
  obtain ⟨c', hc'⟩ := ProjectiveVarieties_1.NumberFieldSubextensions.exi_115 (map (algebraMap ℤ ℚ) b)
  have z : ∀ f : MvPolynomial (Fin p) ℤ, pderiv none (rename some f) = 0 := fun f => pderiv_eq_zero_of_notMem_vars fun m => by simpa using mem_vars_rename _ _ m
  have d : pderiv none (rename some b * X none - rename some a) = rename some b := by simp [z]
  refine ⟨rename some b * X none - rename some a, c + c', ?_, by rwa [d, aeval_rename], fun F _ _ y e m => ?_⟩
  · rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
    exact sub_eq_zero.2 (mul_div_cancel₀ _ n)
  · rw [d, aeval_rename] at m
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm, ← eq_div_iff m] at e
    have h1 := hc F (y ∘ some)
    have h2 := hc' F (y ∘ some)
    rw [aeval_map_algebraMap] at h1 h2
    rw [e, Nat.cast_add, add_mul]
    exact (ProjectiveVarieties_1.NumberFieldSubextensions.height_ratio_le _ _).trans (add_le_add h1 h2)
theorem atlas_number_field_polynomial : ArithmeticAtlasHypotheses → dedekind_number_field_condition_10 := fun _ => dedekind_number_field_condition_holds_6

end ProjectiveVarieties_1.B
