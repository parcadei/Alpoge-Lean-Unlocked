import P.Core_M74642

namespace ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
open w_arith

theorem finite_logarithmic_condition_holds : finite_logarithmic_condition := by
  intro log_terms_le_fractional_powers par cert h_arg_3256 B hB j hj
  obtain ⟨field_tower_derivation_property_of_uniformity, hunit, hsize, h_loc_13610⟩ := par j hj
  have h_linIndep_45 : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (exists_adjoin_coeffs_of_valuation_cover j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ exists_adjoin_coeffs_of_valuation_cover j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h_loc_16015 : The_100 (fiber_count_rigidity j) (depth j) (logarithmic_index j) (growth_index_2 j)
      (MultivariatePolynomialCoefficients.polynomial_rank_bound 2 (depth j) (growth_index_2 j)) :=
    cert _ _ _ (5 * exists_adjoin_coeffs_of_valuation_cover j) _ _ hT h_linIndep_45 (by omega) (by unfold growth_index_2; omega)
      (log_terms_le_fractional_powers (log_index j) (exists_adjoin_coeffs_of_valuation_cover j) hunit)
  have h_loc_14243 := hB (bid_100 (fiber_count_rigidity j)) (Fin 3) (Place_1 (fiber_count_rigidity j)) (depth j + 1) 2
    (3 * fiber_count_rigidity j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) h_loc_13610 (by omega)
  refine h_arg_3256 j (fiber_count_rigidity j) (depth j) (logarithmic_index j) (growth_index_2 j) _ (size j) _ (by omega)
    (by unfold fiber_count_rigidity; omega) h_linIndep_45 (by unfold growth_index_2; omega) field_tower_derivation_property_of_uniformity le_rfl
    (by unfold height_error_term; omega) h_loc_16015 ?_
  exact DifferentialHypotheses.mono h_loc_14243 (by unfold height_error_term; omega) (by unfold height_error_term; omega)

end ExplicitBounds_1.MultivariatePolynomialBounds.PolynomialLogBounds
