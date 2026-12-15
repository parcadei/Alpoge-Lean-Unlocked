import P.ExistsRationalShiftDiagonal_M83051
import P.ValuationEqExpNegOrder_M32220

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem ne_constant_of_order_one_1 (hC : place_order_of_nonzero_constant_eq_zero) (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.valuation_eq_exp_neg_order] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem regular_derivation_of_parameter (hX : extension_polynomial_criterion) (hR : intermediate_field_polynomial_principle) (P : Place_1 k F) {t : F}
    (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.finrank_le_sum_local_contributions 0 f) :
    P.finrank_le_sum_local_contributions 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem derivative_order_eq_of_uniformizers (hX : extension_polynomial_criterion) (hO : interpolation_polynomial_extension_condition) (hM : intermediate_field_polynomial_condition_52)
    (hE : frame_nonempty_of_pos) (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (Φ : Frame k F) (P : Place_1 k F) {z t : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) : P.valuation_pow_degree_le_of_total_degree_le (Φ.D z) = P.valuation_pow_degree_le_of_total_degree_le (Φ.D t) := by
  obtain ⟨IsHypersurfacePresentation, h_loc_9617⟩ := hE k F t (ne_constant_of_order_one_1 hC P ht)
  obtain ⟨ReductionBounds, hDz⟩ := hE k F z (ne_constant_of_order_one_1 hC P hz)
  have hΦ : Φ.D z = Φ.D t * IsHypersurfacePresentation z := by
    conv_lhs => rw [hO k F IsHypersurfacePresentation Φ.D t h_loc_9617]
    rw [Derivation.smul_apply, smul_eq_mul]
  have height_bound_prod : IsHypersurfacePresentation z * ReductionBounds t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F ReductionBounds IsHypersurfacePresentation z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, h_loc_9617]
  have h_loc_8439 : IsHypersurfacePresentation z ≠ 0 := left_ne_zero_of_mul_eq_one height_bound_prod
  have exc_101 : ReductionBounds t ≠ 0 := right_ne_zero_of_mul_eq_one height_bound_prod
  have h_ne_zero_105 : P.finrank_le_sum_local_contributions 0 (IsHypersurfacePresentation z) :=
    regular_derivation_of_parameter hX hR P ht IsHypersurfacePresentation h_loc_9617 (Or.inr (by rw [hz]; norm_num))
  have hgt : P.finrank_le_sum_local_contributions 0 (ReductionBounds t) :=
    regular_derivation_of_parameter hX hR P hz ReductionBounds hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.valuation_pow_degree_le_of_total_degree_le (IsHypersurfacePresentation z) + P.valuation_pow_degree_le_of_total_degree_le (ReductionBounds t) = 0 := by
    rw [← hM k F P _ _ h_loc_8439 exc_101, height_bound_prod, P.neighborhood_condition_prod hM]
  have h1 := (P.filtration_iff_le_valuation h_loc_8439).mp h_ne_zero_105
  have h2 := (P.filtration_iff_le_valuation exc_101).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.deriv_ne_zero_of_order_one_1 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 h_loc_8439]
  omega

theorem algebraic_field_valuation_condition : valuation_span_condition := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [CartierDivisor.divisor_of_function_apply _ (hF k F Φ)]
  rw [derivative_order_eq_of_uniformizers hX hO hM hE hC hR Φ P (P.rec_101 hP) hz]

end w_arith.IntermediateFieldIndependence_2
