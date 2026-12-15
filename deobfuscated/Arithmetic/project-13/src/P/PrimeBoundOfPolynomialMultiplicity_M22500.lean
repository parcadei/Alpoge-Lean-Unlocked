import P.FinitePrimeHypothesis_M34622

noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
open Ari_102.Pri_101.PolynomialElimination_2 w_arith.AllDegreesForm_1

theorem prime_bound_of_polynomial_multiplicity (hF : finite_prime_hypothesis) (hL : polynomial_multiplicity_condition_3) : witt_lift_with_theta_translation := by
  intro p _ ι _ _ dep
  obtain ⟨c, hc⟩ := exists_witt_exponential_coefficients (p := p)
  obtain ⟨π, hπ, h_le_5128⟩ := hF p dep c hc
  refine ⟨π, integer_weight_polynomial p dep c (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), residue_character dep c (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), hπ, h_le_5128, ?_⟩
  intro A _ _ D t ht h_loc_11894
  obtain ⟨ϱ, ν, hl, trace_bound_of_entry_bounds⟩ := hL p dep (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) c hc A D t ht h_loc_11894
  exact ⟨ϱ, ν, hl, fun x y hxy => trace_bound_of_entry_bounds x y hxy⟩

end w_arith.AllDegreesForm_1.CMFieldProperties_1.WittCoordinates
