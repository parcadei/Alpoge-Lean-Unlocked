import P.SharpMordellConjectureHolds_M14962
import P.SharpMordellBoundOfScaledEstimate_M49916
import P.ExistsFieldModelOfSaturation_M11767
import P.SmoothCurveArithmeticDescent_M94391

namespace w_arith.SmoothCurve_1

theorem number_field_polynomial_statement : sharp_mordell_reduction_1 := UniformTestBounds.smooth_curve_arithmetic_descent UniformTestBounds.arithmetic_descent_hypotheses

theorem sharp_mordell_condition_holds_1 : scaled_estimate_sharp_mordell_condition := field_bound_of_polynomial_bound_2 sharp_mordell_conjecture_holds_2 number_field_polynomial_statement

theorem number_field_pair_relation (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.prime_matrix_condition_of_siegel_geometry + P.residue_degree_eq_finrank_of_surjective) :
    IsGLB {h | P.pair_height_bound h} (coefficient_height_bound_2 F P) := by
  obtain ⟨N, Φ, hΦ⟩ := exists_field_model_of_saturation _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := sharp_mordell_conjecture_holds_2 _ _ hyp (Φ i).toEtaleMarkedSchemeFamily _ _ _ _ _ (Φ i).relative_function_field_iff_valuation_patch_cover (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := number_field_polynomial_statement _ _ hyp (Φ i).toEtaleMarkedSchemeFamily _ _ _ _ _ (Φ i).relative_function_field_iff_valuation_patch_cover (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end w_arith.SmoothCurve_1
