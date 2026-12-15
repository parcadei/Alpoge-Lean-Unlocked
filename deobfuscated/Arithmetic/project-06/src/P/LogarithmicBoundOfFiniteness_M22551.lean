import P.CountingScaleEstimate_M60106
import P.CountingScaleBoundsOfCardBounds_M54505
import P.IsTermGroupedCoefficients_M56307

namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4

theorem common_zero_bound_of_complexity (a : ℕ) (h : MultivariatePolynomialCoefficients.bounded_period_expansion MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound) : @card_common_zeros_le_of_not_dvd (polynomial_size_bounds_1 a) := by
  intro d n M
  show ∀ (p : ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (MultivariatePolynomialCoefficients.four_parameter_polynomial_complexity_bound d n M) (fueter_polya_parameter_bound d n M) with hle | hle
  · simpa only [Pol_100.eq_zero_of_grid_vanishing, min_eq_left hle] using h d n M
  · simpa only [Pol_100.eq_zero_of_grid_vanishing, min_eq_right hle] using is_term_grouped_coefficients d n M

theorem logarithmic_bound_of_finiteness (h : counting_scale_bounds_of_card_bounds) : triple_place_condition.logarithmic_sum_bound := by
  intro hS F hF ι κ φ _ _ _ n s a k hι hκ hφ hn hna hs hak
  letI := polynomial_size_bounds_1 a
  have a1 : 1 ≤ a := hn.trans_le hna
  refine counting_scale_estimate (common_zero_bound_of_complexity a hS) (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn (hna.trans hak)
    (h ι κ φ n s a k hι hκ hφ hn hna hs hak) fun x wf hτ => hF _ (5 * a ^ 2) wf hτ ?_ ?_
  · show Fintype.card (CompatibleLevelOperators ι κ φ s) ≤ 5 * a ^ 2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hs hφ, Nat.mul_le_mul hs hι]
  · show n ≤ 5 * a ^ 2
    nlinarith

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
